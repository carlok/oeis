import Mathlib

/-!
# Layman's (L)-sieve transform converges to the triangular numbers (OEIS A152009)

The (L)-sieve transform of a set `B` of positive integers: start from the
positive integers `1, 2, 3, ...`; remove the first term and record it; from the
resulting sequence delete every term whose (1-based) index lies in `B`; repeat.
The transform `LST B` is the set of recorded terms.

Layman conjectured (A152009, 2008) that iterating `LST` from any initial
sequence converges to the triangular numbers. We prove the quantitative form:
if `B` contains a positive integer and misses infinitely many positive
integers, then for every `k ≥ 1` and every `r ≥ 2k - 1`, the iterate
`LST^[r] B` agrees with `{T 1, ..., T k}` on `[0, T k]`, where `T i = i(i+1)/2`.
-/

namespace OeisA152009

open Function

/-- The `j`-th positive integer not in `B`, counting from `j = 1`. -/
noncomputable def c (B : Set ℕ) (j : ℕ) : ℕ := Nat.nth (fun m => 0 < m ∧ m ∉ B) (j - 1)

/-- Stage `n` of the sieve, as a 0-indexed sequence. Stage `0` is `1, 2, 3, ...`.
Stage `n + 1` drops the first term of stage `n`; in what remains, the term with
1-based index `q` is `stage B n q`, and the survivors are those whose index is the
`1`st, `2`nd, ... positive integer not in `B`. -/
noncomputable def stage (B : Set ℕ) : ℕ → ℕ → ℕ
  | 0 => fun i => i + 1
  | n + 1 => fun i => stage B n (c B (i + 1))

/-- The (L)-sieve transform: the first terms of the successive stages. -/
noncomputable def lst (B : Set ℕ) : Set ℕ := Set.range fun n => stage B n 0

section Proof

open Classical

/-- Triangular numbers, defined recursively. -/
def tr : ℕ → ℕ
  | 0 => 0
  | k + 1 => tr k + (k + 1)

lemma tr_succ (k : ℕ) : tr (k + 1) = tr k + (k + 1) := rfl

lemma tr_strictMono : StrictMono tr :=
  strictMono_nat_of_lt_succ fun k => by rw [tr_succ]; omega

lemma two_mul_tr (k : ℕ) : 2 * tr k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tr_succ, mul_add, ih]; ring

lemma tr_eq (k : ℕ) : tr k = k * (k + 1) / 2 := by
  rw [← two_mul_tr]; omega

lemma one_le_tr {k : ℕ} (hk : 1 ≤ k) : 1 ≤ tr k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [tr_succ]; omega

def IsTri (m : ℕ) : Prop := ∃ t, m = tr t

lemma not_tri_of_between {s m : ℕ} (h1 : tr s < m) (h2 : m < tr (s + 1)) : ¬ IsTri m := by
  rintro ⟨t, rfl⟩
  have a := tr_strictMono.lt_iff_lt.mp h1
  have b := tr_strictMono.lt_iff_lt.mp h2
  omega

/-- `X` agrees with the triangular numbers on `[1, M]`. -/
def Agree (X : Set ℕ) (M : ℕ) : Prop := ∀ m, 0 < m → m ≤ M → (m ∈ X ↔ IsTri m)

lemma Agree.mono {X : Set ℕ} {M M' : ℕ} (h : Agree X M) (hM : M' ≤ M) : Agree X M' :=
  fun m h0 hm => h m h0 (hm.trans hM)

def NM (X : Set ℕ) (m : ℕ) : Prop := 0 < m ∧ m ∉ X

def NT (m : ℕ) : Prop := 0 < m ∧ ¬ IsTri m

lemma count_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ m < n, (p m ↔ q m)) : Nat.count p n = Nat.count q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (fun m hm => h m (by omega))]
    by_cases hp : p n
    · have hq := (h n (by omega)).mp hp
      simp [hp, hq]
    · have hq : ¬ q n := fun hq => hp ((h n (by omega)).mpr hq)
      simp [hp, hq]

lemma count_le_self (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : Nat.count p n ≤ n := by
  rw [Nat.count_eq_card_filter_range]
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma count_NT_tr (i : ℕ) : Nat.count NT (tr (i + 1)) = tr i := by
  induction i with
  | zero => simp [tr, Nat.count_succ, NT]
  | succ i ih =>
    rw [tr_succ (i + 1), Nat.count_add, ih, Nat.count_succ']
    have h0 : ¬ NT (tr (i + 1) + 0) := fun h => h.2 ⟨i + 1, by simp⟩
    have hrest : Nat.count (fun k => NT (tr (i + 1) + (k + 1))) (i + 1) = i + 1 := by
      rw [count_congr (q := fun _ => True)]
      · simp
      · intro m hm
        simp only [iff_true]
        refine ⟨by omega, not_tri_of_between (s := i + 1) (by omega) ?_⟩
        rw [tr_succ (i + 1)]; omega
    rw [if_neg h0, hrest, tr_succ i]

lemma NT_pred_tr {i : ℕ} (hi : 1 ≤ i) : NT (tr (i + 1) - 1) := by
  have h := tr_succ i
  exact ⟨by omega, not_tri_of_between (s := i) (by omega) (by omega)⟩

lemma count_NT_pred_tr {i : ℕ} (hi : 1 ≤ i) : Nat.count NT (tr (i + 1) - 1) = tr i - 1 := by
  have h := count_NT_tr i
  have hs := tr_succ i
  have e : tr (i + 1) = (tr (i + 1) - 1) + 1 := by omega
  rw [e, Nat.count_succ, if_pos (NT_pred_tr hi)] at h
  omega

lemma agree_NM {X : Set ℕ} {M : ℕ} (hX : Agree X M) : ∀ m < M + 1, (NM X m ↔ NT m) := by
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simp [NM, NT]
  · simp only [NM, NT, hX m h0 (by omega)]

/-- One step of the orbit: `F X j = c X j + 1`. -/
noncomputable def F (X : Set ℕ) (j : ℕ) : ℕ := c X j + 1

/-- The recorded terms are the orbit of `1` under `F`. -/
noncomputable def orb (X : Set ℕ) (n : ℕ) : ℕ := (F X)^[n] 1

lemma orb_succ (X : Set ℕ) (n : ℕ) : orb X (n + 1) = F X (orb X n) := by
  simp only [orb, Function.iterate_succ_apply']

lemma stage_eq (B : Set ℕ) (n i : ℕ) : stage B n i = (F B)^[n] (i + 1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    show stage B n (c B (i + 1)) = _
    rw [ih, Function.iterate_succ_apply]
    rfl

lemma lst_eq (X : Set ℕ) : lst X = Set.range (orb X) := by
  unfold lst orb
  congr 1
  funext n
  simpa using stage_eq X n 0

lemma zero_not_mem_lst (X : Set ℕ) : 0 ∉ lst X := by
  rw [lst_eq]
  rintro ⟨n, hn⟩
  cases n with
  | zero => simp [orb] at hn
  | succ n => rw [orb_succ] at hn; simp [F] at hn

lemma nth_ge {X : Set ℕ} (hinf : (Set.ofPred (NM X)).Infinite) (n : ℕ) :
    n + 1 ≤ Nat.nth (NM X) n := by
  induction n with
  | zero =>
    have := (Nat.nth_mem_of_infinite hinf 0).1
    omega
  | succ n ih =>
    have := Nat.nth_strictMono hinf (Nat.lt_add_one n)
    omega

lemma lt_F {X : Set ℕ} (hinf : (Set.ofPred (NM X)).Infinite) (j : ℕ) : j < F X j := by
  have := nth_ge hinf (j - 1)
  show j < Nat.nth (NM X) (j - 1) + 1
  omega

lemma orb_strictMono {X : Set ℕ} (hinf : (Set.ofPred (NM X)).Infinite) : StrictMono (orb X) :=
  strictMono_nat_of_lt_succ fun n => by rw [orb_succ]; exact lt_F hinf _

/-- Exact step: if `X` agrees with the triangular numbers up to `T (j+1) - 1`,
then `F X (T j) = T (j + 1)`. -/
lemma F_tr_exact {X : Set ℕ} {j : ℕ} (hj : 1 ≤ j) (hX : Agree X (tr (j + 1) - 1)) :
    F X (tr j) = tr (j + 1) := by
  have hs := tr_succ j
  have h1 := one_le_tr hj
  have hag := agree_NM hX
  have hpL : NM X (tr (j + 1) - 1) := (hag _ (by omega)).mpr (NT_pred_tr hj)
  have hcount : Nat.count (NM X) (tr (j + 1) - 1) = tr j - 1 := by
    rw [count_congr (fun m hm => hag m (by omega))]
    exact count_NT_pred_tr hj
  have key := Nat.nth_count hpL
  rw [hcount] at key
  show Nat.nth (NM X) (tr j - 1) + 1 = tr (j + 1)
  rw [key]
  omega

/-- Lower step: if `X` agrees with the triangular numbers up to `T k`, then
`F X (T k) ≥ T (k + 1)`. -/
lemma F_tr_lower {X : Set ℕ} {k : ℕ} (hk : 1 ≤ k) (hX : Agree X (tr k))
    (hinf : (Set.ofPred (NM X)).Infinite) : tr (k + 1) ≤ F X (tr k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e1 := tr_succ k'
  have e2 := tr_succ (k' + 1)
  have key : Nat.count (NM X) (tr (k' + 1 + 1) - 1) ≤ tr (k' + 1) - 1 := by
    have e : tr (k' + 1 + 1) - 1 = (tr (k' + 1) + 1) + k' := by omega
    rw [e, Nat.count_add, count_congr (agree_NM hX), Nat.count_succ, count_NT_tr]
    have hn : ¬ NT (tr (k' + 1)) := fun h => h.2 ⟨k' + 1, rfl⟩
    rw [if_neg hn]
    have := count_le_self (fun i => NM X (tr (k' + 1) + 1 + i)) k'
    omega
  have := (Nat.count_le_iff_le_nth hinf).mp key
  show tr (k' + 1 + 1) ≤ Nat.nth (NM X) (tr (k' + 1) - 1) + 1
  omega

lemma agree_range {x : ℕ → ℕ} (hx : StrictMono x) {s M : ℕ}
    (hpre : ∀ i < s, x i = tr (i + 1)) (hs : M < x s) (hM : M < tr (s + 1)) :
    Agree (Set.range x) M := by
  intro m hm0 hmM
  constructor
  · rintro ⟨n, rfl⟩
    by_cases hn : n < s
    · exact ⟨n + 1, hpre n hn⟩
    · exact absurd (hx.monotone (not_lt.mp hn)) (by omega)
  · rintro ⟨t, rfl⟩
    have ht1 : 1 ≤ t := by
      rcases t with _ | t
      · simp [tr] at hm0
      · omega
    have hts : t < s + 1 := tr_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hmM hM)
    refine ⟨t - 1, ?_⟩
    rw [hpre (t - 1) (by omega)]
    congr 1
    omega

/-- Agreement up to `T k` gives agreement up to `T (k+1) - 1` one round later. -/
lemma step1 {X : Set ℕ} {k : ℕ} (hk : 1 ≤ k) (hX : Agree X (tr k))
    (hinf : (Set.ofPred (NM X)).Infinite) : Agree (lst X) (tr (k + 1) - 1) := by
  rw [lst_eq]
  have hpre : ∀ i < k, orb X i = tr (i + 1) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [orb_succ, ih (by omega)]
      have := tr_strictMono.monotone (show i + 1 + 1 ≤ k by omega)
      exact F_tr_exact (by omega) (hX.mono (by omega))
  have hk' : tr (k + 1) ≤ orb X k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [orb_succ, hpre k' (by omega)]
    exact F_tr_lower hk hX hinf
  have := tr_succ k
  exact agree_range (orb_strictMono hinf) hpre (by omega) (by omega)

/-- Agreement up to `T (k+1) - 1` gives agreement up to `T (k+1)` one round later. -/
lemma step2 {X : Set ℕ} {k : ℕ} (hX : Agree X (tr (k + 1) - 1))
    (hinf : (Set.ofPred (NM X)).Infinite) : Agree (lst X) (tr (k + 1)) := by
  rw [lst_eq]
  have hpre : ∀ i < k + 1, orb X i = tr (i + 1) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [orb_succ, ih (by omega)]
      have := tr_strictMono.monotone (show i + 1 + 1 ≤ k + 1 by omega)
      exact F_tr_exact (by omega) (hX.mono (by omega))
  have hs : tr (k + 1) < orb X (k + 1) := by
    rw [← hpre k (by omega)]
    exact orb_strictMono hinf (Nat.lt_succ_self k)
  exact agree_range (orb_strictMono hinf) hpre hs (tr_strictMono (Nat.lt_succ_self _))

lemma F_ge_two {X : Set ℕ} (hinf : (Set.ofPred (NM X)).Infinite) {b : ℕ} (hb : b ∈ X)
    (hb0 : 0 < b) {j : ℕ} (hj : b ≤ j) : j + 2 ≤ F X j := by
  have key : Nat.count (NM X) (j + 1) ≤ j - 1 := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have e : j + 1 = (b' + 1) + (j - b' - 1 + 1) := by omega
    have h0 : ¬ NM X 0 := fun h => absurd h.1 (lt_irrefl 0)
    have hb' : ¬ NM X (b' + 1 + 0) := fun h => h.2 (by simpa using hb)
    rw [e, Nat.count_add, Nat.count_succ' (n := b'), Nat.count_succ' (n := j - b' - 1),
      if_neg h0, if_neg hb']
    have := count_le_self (fun k => NM X (k + 1)) b'
    have := count_le_self (fun k => NM X (b' + 1 + (k + 1))) (j - b' - 1)
    omega
  have := (Nat.count_le_iff_le_nth hinf).mp key
  show j + 2 ≤ Nat.nth (NM X) (j - 1) + 1
  omega

lemma good_lst {X : Set ℕ} (hinf : (Set.ofPred (NM X)).Infinite) (hb : ∃ b ∈ X, 0 < b) :
    (Set.ofPred (NM (lst X))).Infinite ∧ ∃ b ∈ lst X, 0 < b := by
  obtain ⟨b, hbX, hb0⟩ := hb
  have hmono := orb_strictMono hinf
  refine ⟨?_, ⟨1, by rw [lst_eq]; exact ⟨0, rfl⟩, one_pos⟩⟩
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  set n := max a b
  refine ⟨orb X n + 1, ⟨by omega, ?_⟩, ?_⟩
  · rw [lst_eq]
    rintro ⟨t, ht⟩
    have hnt : n < t := hmono.lt_iff_lt.mp (by omega)
    have h1 : orb X (n + 1) ≤ orb X t := hmono.monotone hnt
    have h2 : orb X n + 2 ≤ orb X (n + 1) := by
      rw [orb_succ]
      exact F_ge_two hinf hbX hb0 (le_trans (le_max_right a b) (hmono.id_le n))
    omega
  · have h3 : n ≤ orb X n := hmono.id_le n
    have h4 : a ≤ n := le_max_left a b
    omega

lemma good_iter {B : Set ℕ} (hinf : (Set.ofPred (NM B)).Infinite) (hb : ∃ b ∈ B, 0 < b) (r : ℕ) :
    (Set.ofPred (NM (lst^[r] B))).Infinite ∧ ∃ b ∈ lst^[r] B, 0 < b := by
  induction r with
  | zero => exact ⟨hinf, hb⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact good_lst ih.1 ih.2

lemma agree_iter {B : Set ℕ} (hinf : (Set.ofPred (NM B)).Infinite) (hb : ∃ b ∈ B, 0 < b)
    (k : ℕ) (hk : 1 ≤ k) : ∀ r, 2 * k - 1 ≤ r → Agree (lst^[r] B) (tr k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro r hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    exact step2 (k := 0) (fun m h0 hm => absurd h0 (by simp [tr] at hm; omega))
      (good_iter hinf hb r').1
  | succ k hk ih =>
    intro r hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 + 1 := ⟨r - 2, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hA := ih r' (by omega)
    have g := good_iter hinf hb r'
    exact step2 (step1 hk hA g.1) (good_lst g.1 g.2).1

end Proof

/-- **Layman's sieve stabilizes on the triangular numbers.** If `B` contains a positive
integer and misses infinitely many positive integers, then for every `k ≥ 1` and every
`r ≥ 2k - 1`, the `r`-th iterate of the (L)-sieve transform, restricted to
`[0, k(k+1)/2]`, is exactly `{i(i+1)/2 : 1 ≤ i ≤ k}`. In particular the iterates
converge to the triangular numbers, as conjectured in OEIS A152009. -/
theorem lst_iterate_prefix (B : Set ℕ) (hB : ∃ b ∈ B, 0 < b)
    (hBc : {m | 0 < m ∧ m ∉ B}.Infinite) (k r : ℕ) (hk : 1 ≤ k) (hr : 2 * k - 1 ≤ r) :
    ∀ n ≤ k * (k + 1) / 2, n ∈ lst^[r] B ↔ ∃ i ∈ Finset.Icc 1 k, n = i * (i + 1) / 2 := by
  have hA := agree_iter (B := B) hBc hB k hk r hr
  intro n hn
  rw [← tr_eq] at hn
  simp_rw [← tr_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · constructor
    · intro h
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [Function.iterate_succ_apply'] at h
      exact absurd h (zero_not_mem_lst _)
    · rintro ⟨i, hi, h⟩
      have := one_le_tr (Finset.mem_Icc.mp hi).1
      omega
  · rw [hA n hn0 hn]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, Finset.mem_Icc.mpr ⟨?_, tr_strictMono.le_iff_le.mp hn⟩, rfl⟩
      rcases t with _ | t
      · simp [tr] at hn0
      · omega
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩

end OeisA152009
