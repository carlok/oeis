// Second, independent exact search for the worst case a(n) of Layman's (L)-sieve.
//
// It answers the same question as worst_case.cpp ("can some starting set B still be wrong on
// [1, T(n)] at round r?") but shares no code with it and keeps a different state:
//
//   one pass reads the membership bits of its input set in order and keeps
//     mu = members read so far,
//     d  = non-members still to read before the next recorded term;
//   on a member:      mu += 1, emit 0;
//   on a non-member:  d -= 1; if d == 0 { emit 1; d = mu + 1 } else emit 0.
//   The emitted bit is the membership of the next position in the output set, and position 1
//   is always a member. No position counter is needed.
//
// r passes are chained by pushing each emitted bit straight into the next pass. The search
// runs breadth-first over the bits of B, keeps each reachable chained state once, and stops
// with "yes" as soon as a bit of round r at a position <= T(n) is not triangular.
// States are spread over hash buckets so that threads can deduplicate them independently.
//
// Build: rustc -O -C target-cpu=native -o worst_case_check worst_case_check.rs
// Run:   ./worst_case_check table 13         a(1..13) with the peak number of states
//        ./worst_case_check decide 18 9      is some B still wrong on [1, T(18)] at round 9?
//                                            (no; with a(17) = 9 this gives a(18) = 9. ~11 GB)
//        optional trailing arguments: THREADS GROUPS (GROUPS > 1 trades time for memory)
use std::env;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

const W: usize = 18; // two 8-bit counters per pass, at most 9 passes
const NB: usize = 256; // hash buckets
type St = [u8; W];

fn t(k: usize) -> usize {
    k * (k + 1) / 2
}

fn tri_table(len: usize) -> Vec<bool> {
    let mut v = vec![false; len + 1];
    let mut k = 1;
    while t(k) <= len {
        v[t(k)] = true;
        k += 1;
    }
    v
}

/// Push `bit` into pass `from` and let the emitted bits cascade to the last pass.
/// Returns the bit emitted by the last pass.
#[inline(always)]
fn feed(s: &mut St, r: usize, from: usize, mut bit: u8) -> u8 {
    let mut i = from;
    while i < r {
        if bit == 1 {
            s[2 * i] += 1;
            bit = 0;
        } else {
            s[2 * i + 1] -= 1;
            if s[2 * i + 1] == 0 {
                s[2 * i + 1] = s[2 * i] + 1;
                bit = 1;
            }
        }
        i += 1;
    }
    bit
}

#[inline(always)]
fn bucket(s: &St) -> usize {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in s.iter() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    ((h >> 40) as usize) % NB
}

struct Outcome {
    fails: bool,
    peak: usize,
}

fn decide(n: usize, r: usize, nthreads: usize, groups: usize, verbose: bool) -> Outcome {
    assert!(r >= 1 && 2 * r <= W, "at most {} passes", W / 2);
    let limit = t(n);
    assert!(limit + 1 <= 255, "the counters are 8-bit: n <= 21");
    let tri = tri_table(limit + r + 2);

    let mut s0: St = [0; W];
    for i in 0..r {
        s0[2 * i + 1] = 1;
    }
    // Every pass emits 1 at position 1 before it reads anything. Deliver those first bits
    // starting from the last pass: its own first bit is position 1 of round r (triangular),
    // and each earlier one cascades down and produces the next bit of round r.
    let mut pos = 2;
    for i in (0..r - 1).rev() {
        let out = feed(&mut s0, r, i + 1, 1);
        if pos <= limit && (out == 1) != tri[pos] {
            return Outcome { fails: true, peak: 0 };
        }
        pos += 1;
    }

    let mut layer: Vec<Vec<St>> = vec![vec![s0]];
    let mut total = 1usize;
    let mut peak = 1usize;
    if limit <= r {
        return Outcome { fails: false, peak };
    }
    for step in 1..=(limit - r) {
        let want = tri[step + r]; // reading bit `step` of B yields position step + r of round r
        let mut new_layer: Vec<Vec<St>> = Vec::new();
        for g in 0..groups {
            let failed = AtomicBool::new(false);
            let next = AtomicUsize::new(0);
            let est = (2 * total / nthreads / NB) * 9 / 8 + 16;
            let layer_ref = &layer;
            let locals: Vec<Vec<Vec<St>>> = thread::scope(|sc| {
                let hs: Vec<_> = (0..nthreads)
                    .map(|_| {
                        sc.spawn(|| {
                            let mut loc: Vec<Vec<St>> = (0..NB)
                                .map(|b| if b % groups == g { Vec::with_capacity(est) } else { Vec::new() })
                                .collect();
                            loop {
                                let i = next.fetch_add(1, Ordering::Relaxed);
                                if i >= layer_ref.len() || failed.load(Ordering::Relaxed) {
                                    break;
                                }
                                for s in layer_ref[i].iter() {
                                    for b in 0..2u8 {
                                        let mut c = *s;
                                        let out = feed(&mut c, r, 0, b);
                                        if (out == 1) != want {
                                            failed.store(true, Ordering::Relaxed);
                                            return loc;
                                        }
                                        let bk = bucket(&c);
                                        if bk % groups == g {
                                            loc[bk].push(c);
                                        }
                                    }
                                }
                            }
                            loc
                        })
                    })
                    .collect();
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            if failed.load(Ordering::Relaxed) {
                return Outcome { fails: true, peak };
            }
            // Regroup the thread-local pieces by bucket, then deduplicate each bucket.
            let mut cols: Vec<Vec<Vec<St>>> = (0..NB).map(|_| Vec::new()).collect();
            for loc in locals {
                for (b, v) in loc.into_iter().enumerate() {
                    if !v.is_empty() {
                        cols[b].push(v);
                    }
                }
            }
            let work: Mutex<Vec<Vec<Vec<St>>>> = Mutex::new(cols.into_iter().filter(|c| !c.is_empty()).collect());
            let done: Mutex<Vec<Vec<St>>> = Mutex::new(Vec::new());
            thread::scope(|sc| {
                for _ in 0..nthreads {
                    sc.spawn(|| loop {
                        let item = work.lock().unwrap().pop();
                        let Some(parts) = item else { break };
                        let len: usize = parts.iter().map(|p| p.len()).sum();
                        let mut v: Vec<St> = Vec::with_capacity(len);
                        for p in parts {
                            v.extend_from_slice(&p);
                        }
                        v.sort_unstable();
                        v.dedup();
                        v.shrink_to_fit();
                        done.lock().unwrap().push(v);
                    });
                }
            });
            new_layer.extend(done.into_inner().unwrap());
        }
        layer = new_layer;
        total = layer.iter().map(|v| v.len()).sum();
        peak = peak.max(total);
        if verbose && (step % 10 == 0 || step == limit - r) {
            eprintln!("  bit {:>3} of {:>3}: {} states", step, limit - r, total);
        }
    }
    Outcome { fails: false, peak }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let cores = thread::available_parallelism().map(|x| x.get()).unwrap_or(4);
    let num = |i: usize, default: usize| args.get(i).and_then(|s| s.parse().ok()).unwrap_or(default);
    match args.get(1).map(|s| s.as_str()) {
        Some("table") => {
            let nmax = num(2, 12);
            let (th, gr) = (num(3, cores), num(4, 1));
            let start = Instant::now();
            let mut r = 1;
            for n in 1..=nmax {
                let mut out = decide(n, r, th, gr, false);
                while out.fails {
                    r += 1;
                    out = decide(n, r, th, gr, false);
                }
                println!("a({}) = {}   peak_states={}   {:.1}s", n, r, out.peak, start.elapsed().as_secs_f64());
            }
        }
        Some("decide") => {
            let (n, r) = (num(2, 10), num(3, 9));
            let (th, gr) = (num(4, cores), num(5, 1));
            let start = Instant::now();
            let out = decide(n, r, th, gr, true);
            println!(
                "n={} r={}: {}   peak_states={}   {:.1}s",
                n,
                r,
                if out.fails { "some B is still wrong at this round" } else { "no B is wrong at this round" },
                out.peak,
                start.elapsed().as_secs_f64()
            );
        }
        _ => eprintln!("usage: {} table NMAX | decide N R   [THREADS GROUPS]", args[0]),
    }
}
