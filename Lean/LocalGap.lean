module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Erdős 287 — a local implication for one pair of prime powers

The statement and definition of the maximum follow Formal Conjectures,
ErdosProblems/287.lean at 072572e53e08a232a06d93b08999e79c6414cb0e.
We prove the implication for a supplied witness, with the original
real-valued reciprocal sum. No hypothesis asserts a witness at every scale.
-/

namespace LocalGap287
open Finset

def maxGap {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  univ.sup fun i : Fin (k - 1) =>
    s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩

/-- The full question, stated as a proposition for comparison. -/
def Question : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 → 3 ≤ maxGap s

/-- Two consecutive omissions in the span force a gap of at least three. -/
theorem gap_of_omissions {k : ℕ} {s : Fin k → ℕ} {a : ℕ}
    (hlo : ∃ i, s i < a) (hhi : ∃ i, a + 1 < s i)
    (miss : ∀ i, s i ≠ a ∧ s i ≠ a + 1) (hs : StrictMono s) :
    3 ≤ maxGap s := by
  obtain ⟨i, hi⟩ := hlo
  obtain ⟨j, hj⟩ := hhi
  let F := univ.filter fun l : Fin k => a + 1 < s l
  have hF : F.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let v := F.min' hF
  have hv : a + 1 < s v := (mem_filter.mp (F.min'_mem hF)).2
  have hiv : i < v := hs.lt_iff_lt.mp (by omega)
  have hpos : 0 < v.val := by omega
  let u : Fin k := ⟨v.val - 1, by omega⟩
  have huv : u < v := by
    change v.val - 1 < v.val
    omega
  have hu : ¬ a + 1 < s u := fun h =>
    (not_le_of_gt huv) (F.min'_le _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hl := miss u
  let z : Fin (k - 1) := ⟨u.val, by omega⟩
  have hvz : (⟨z.val + 1, by omega⟩ : Fin k) = v := by
    apply Fin.ext
    change v.val - 1 + 1 = v.val
    omega
  unfold maxGap
  refine le_trans ?_ (Finset.le_sup (f := fun l : Fin (k - 1) =>
    s ⟨l.val + 1, by omega⟩ - s ⟨l.val, by omega⟩) (mem_univ z))
  rw [hvz]
  change 3 ≤ s v - s u
  omega

/-- Clear one denominator without spending a factor p in the multiplier. -/
private theorem clear_one {p : ℕ} (e n : ℕ) (h : ¬ p ^ e ∣ n) :
    ∃ c : ℕ, ¬ p ∣ c ∧ p * n ∣ p ^ e * c := by
  induction e generalizing n with
  | zero => simp at h
  | succ e ih =>
    by_cases hn : p ∣ n
    · obtain ⟨m, rfl⟩ := hn
      have hm : ¬ p ^ e ∣ m := by
        intro hd
        exact h (by rw [pow_succ']; exact Nat.mul_dvd_mul_left p hd)
      obtain ⟨c, hc, hmc⟩ := ih m hm
      refine ⟨c, hc, ?_⟩
      rw [pow_succ', mul_assoc p (p ^ e) c]
      exact Nat.mul_dvd_mul_left p hmc
    · exact ⟨n, hn, Nat.mul_dvd_mul_right (by rw [pow_succ']; exact dvd_mul_right _ _) n⟩

/-- Clear all lower levels at once. -/
private theorem clear_all {p : ℕ} (hp : p.Prime) (e : ℕ) (S : Finset ℕ) :
    ∃ W : ℕ, ¬ p ∣ W ∧ ∀ n ∈ S, ¬ p ^ e ∣ n → p * n ∣ p ^ e * W := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, hp.not_dvd_one, by simp⟩
  | @insert n S _ ih =>
    obtain ⟨W, hW, hS⟩ := ih
    by_cases hn : p ^ e ∣ n
    · refine ⟨W, hW, ?_⟩
      intro m hm
      rcases mem_insert.mp hm with rfl | hm
      · exact fun h => (h hn).elim
      exact hS m hm
    · obtain ⟨c, hc, hnc⟩ := clear_one e n hn
      refine ⟨W*c, fun h => (hp.dvd_mul.mp h).elim hW hc, ?_⟩
      intro m hm h
      rw [← mul_assoc]
      rcases mem_insert.mp hm with rfl | hm
      · rw [mul_right_comm]
        exact dvd_mul_of_dvd_left hnc _
      exact dvd_mul_of_dvd_left (hS m hm h) _

private theorem clear_exact {S : Finset ℕ} (hpos : ∀ n ∈ S, 0 < n)
    (hs : ∑ n ∈ S, 1 / (n : ℝ) = 1) {D : ℕ} (hD : ∀ n ∈ S, n ∣ D) :
    ∑ n ∈ S, D / n = D := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_sum]
  calc
    _ = ∑ n ∈ S, (D : ℝ) * (1 / (n : ℝ)) := by
      refine sum_congr rfl fun n hn => ?_
      rw [Nat.cast_div (hD n hn) (by exact_mod_cast (hpos n hn).ne')]
      ring
    _ = _ := by rw [← mul_sum, hs, mul_one]

/-- At the top p-level, clearing any cofactor denominator H gives a
sum divisible by p. Lower levels may contain arbitrary denominators. -/
theorem top_dvd {S : Finset ℕ} (hpos : ∀ n ∈ S, 0 < n)
    (hs : ∑ n ∈ S, 1 / (n : ℝ) = 1) {p e H : ℕ} (hp : p.Prime) (he : 0 < e)
    (hH : ∀ n ∈ S, p ^ e ∣ n → n / p ^ e ∣ H) :
    p ∣ ∑ n ∈ S.filter (fun n => p ^ e ∣ n), H / (n / p ^ e) := by
  obtain ⟨W, hW, hclear⟩ := clear_all hp e S
  let D := p ^ e * W * H
  have above (n : ℕ) (hn : n ∈ S) (ht : p ^ e ∣ n) :
      D = n * (W * (H / (n / p ^ e))) := by
    calc
      D = p ^ e * W * ((n / p ^ e) * (H / (n / p ^ e))) := by
        rw [Nat.mul_div_cancel' (hH n hn ht)]
      _ = p ^ e * (n / p ^ e) * (W * (H / (n / p ^ e))) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' ht]
  have below (n : ℕ) (hn : n ∈ S) (ht : ¬ p ^ e ∣ n) :
      p * n ∣ D := dvd_mul_of_dvd_left (hclear n hn ht) _
  have hD (n : ℕ) (hn : n ∈ S) : n ∣ D := by
    by_cases h : p ^ e ∣ n
    · exact ⟨_, above n hn h⟩
    exact dvd_trans (dvd_mul_left n p) (below n hn h)
  have hfull : p ∣ ∑ n ∈ S, D / n := by
    rw [clear_exact hpos hs hD]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _) _
  have hrest : p ∣ ∑ n ∈ S.filter (fun n => ¬ p ^ e ∣ n), D / n := by
    apply Finset.dvd_sum
    intro n hn
    obtain ⟨hsn, ht⟩ := mem_filter.mp hn
    obtain ⟨c, hc⟩ := below n hsn ht
    refine ⟨c, ?_⟩
    rw [hc, mul_comm p n, mul_assoc, Nat.mul_div_cancel_left _ (hpos n hsn)]
  rw [← sum_filter_add_sum_filter_not S (fun n => p ^ e ∣ n)] at hfull
  have htop : p ∣ ∑ n ∈ S.filter (fun n => p ^ e ∣ n), D / n :=
    (Nat.dvd_add_iff_left hrest).mpr hfull
  have hwtop : p ∣ W * ∑ n ∈ S.filter (fun n => p ^ e ∣ n), H / (n / p ^ e) := by
    rw [mul_sum]
    convert htop using 1
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hsn, ht⟩ := mem_filter.mp hn
    rw [above n hsn ht, Nat.mul_div_cancel_left _ (hpos n hsn)]
  exact (hp.dvd_mul.mp hwtop).resolve_left hW

/-- A numerical sufficient condition that forces every top multiple out. -/
theorem omit_top {S : Finset ℕ} (hpos : ∀ n ∈ S, 0 < n)
    (hs : ∑ n ∈ S, 1 / (n : ℝ) = 1) {p e H b : ℕ} (hp : p.Prime) (he : 0 < e)
    (hcap : ∀ n ∈ S, n < (b+1) * p ^ e)
    (hH : ∀ j ∈ Icc 1 b, j ∣ H) (hHpos : 0 < H)
    (hsmall : ∑ j ∈ Icc 1 b, H / j < p) :
    ∀ n ∈ S, ¬ p ^ e ∣ n := by
  let Y := S.filter fun n => p ^ e ∣ n
  have ht : 0 < p ^ e := pow_pos hp.pos _
  have hmem (n : ℕ) (hn : n ∈ Y) : n / p ^ e ∈ Icc 1 b := by
    obtain ⟨hsn,hd⟩ := mem_filter.mp hn
    have hu := (Nat.div_lt_iff_lt_mul ht).mpr (hcap n hsn)
    have hl := Nat.div_pos (Nat.le_of_dvd (hpos n hsn) hd) ht
    exact mem_Icc.mpr ⟨hl, by omega⟩
  have hii : Set.InjOn (fun n => n / p ^ e) (Y : Set ℕ) := by
    intro m hm n hn hmn
    exact (Nat.mul_div_cancel' (mem_filter.mp hm).2).symm.trans
      ((congrArg (fun z => p ^ e * z) hmn).trans (Nat.mul_div_cancel' (mem_filter.mp hn).2))
  have hsub : Y.image (fun n => n / p ^ e) ⊆ Icc 1 b := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
    exact hmem n hn
  have hbound : ∑ n ∈ Y, H / (n / p ^ e) < p := by
    refine lt_of_le_of_lt ?_ hsmall
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun j => H / j) hsub
      (by intros; exact Nat.zero_le _)
    rw [sum_image hii] at hle
    exact hle
  have hd : p ∣ ∑ n ∈ Y, H / (n / p ^ e) :=
    top_dvd hpos hs hp he (fun n hn ht' => hH _ (hmem n (mem_filter.mpr ⟨hn,ht'⟩)))
  intro n hn htn
  have hsum : 0 < ∑ m ∈ Y, H / (m / p ^ e) := by
    refine sum_pos (fun m hm => ?_) ⟨n, mem_filter.mpr ⟨hn, htn⟩⟩
    exact Nat.div_pos (Nat.le_of_dvd hHpos (hH _ (hmem m hm))) (mem_Icc.mp (hmem m hm)).1
  exact hbound.not_ge (Nat.le_of_dvd hsum hd)

/-- If M/a ≤ 2.7182818283 < exp 1, the reciprocals above a cannot sum to one. -/
theorem first_le_harmonic {S : Finset ℕ} {a M : ℕ} (ha : 0 < a) (ham : a ≤ M)
    (hM : ∀ n ∈ S, n ≤ M) (hsize : 10000000000 * M ≤ 27182818283 * a)
    (hs : ∑ n ∈ S, 1 / (n : ℝ) = 1) : ∃ n ∈ S, n ≤ a := by
  by_contra! h
  have hn : S ⊆ Icc (a + 1) M := fun n hn => mem_Icc.mpr ⟨h n hn, hM n hn⟩
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hm' : 0 < (M : ℝ) := by exact_mod_cast ha.trans_le ham
  have hsmall : Real.log M - Real.log a < 1 := by
    rw [← Real.log_div hm'.ne' ha'.ne', Real.log_lt_iff_lt_exp (by positivity)]
    apply lt_of_le_of_lt (b := (27182818283 : ℝ) / 10000000000)
    · rw [div_le_div_iff₀ ha' (by norm_num : (0 : ℝ) < 10000000000)]
      have h' : (10000000000 : ℝ) * M ≤ 27182818283 * a := by exact_mod_cast hsize
      linarith
    exact lt_of_eq_of_lt (by norm_num) Real.exp_one_gt_d9
  let f (n : ℕ) := Real.log ((n : ℝ) - 1)
  have heq : ∑ n ∈ Icc (a + 1) M, (f (n + 1) - f n) =
      Real.log M - Real.log a := by
    by_cases hlt : a + 1 ≤ M
    · rw [sum_Icc_sub hlt]
      simp [f]
    · have hma : M = a := by omega
      simp [hma]
  have hle : (1 : ℝ) ≤ Real.log M - Real.log a := by
    calc
      1 = ∑ n ∈ S, 1 / (n : ℝ) := hs.symm
      _ ≤ ∑ n ∈ Icc (a + 1) M, 1 / (n : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hn (by intros; positivity)
      _ ≤ ∑ n ∈ Icc (a + 1) M, (f (n + 1) - f n) := by
        refine sum_le_sum fun n hn' => ?_
        have h1 : (1 : ℝ) < n := by
          exact_mod_cast (show 1 < n from lt_of_lt_of_le (by omega) (mem_Icc.mp hn').1)
        have h2 : (0 : ℝ) < n := by linarith
        have h3 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr h1) h2)
        rw [Real.log_div (sub_pos.mpr h1).ne' h2.ne', sub_div, div_self h2.ne'] at h3
        simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        linarith
      _ = _ := heq
  exact hsmall.not_ge hle

/-- A gap follows from a forbidden pair just above the harmonic threshold. -/
theorem gap_at_cut_harmonic {k : ℕ} {s : Fin k → ℕ} {a M : ℕ}
    (hs : StrictMono s) (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (hM : ∀ i, s i ≤ M) (hlast : ∃ i, s i = M)
    (ha : 0 < a) (hbelow : a + 1 ≤ M) (hsize : 10000000000 * M ≤ 27182818283 * a)
    (miss : ∀ i, s i ≠ a ∧ s i ≠ a + 1) : 3 ≤ maxGap s := by
  have hsub : ∀ n ∈ univ.image s, n ≤ M := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact hM i
  have hmass : ∑ n ∈ univ.image s, 1 / (n : ℝ) = 1 := by
    rw [sum_image hs.injective.injOn]
    exact hsum
  obtain ⟨n, hn, hna⟩ := first_le_harmonic ha (by omega : a ≤ M) hsub hsize hmass
  obtain ⟨i, _, rfl⟩ := mem_image.mp hn
  obtain ⟨j, hj⟩ := hlast
  exact gap_of_omissions ⟨i, lt_of_le_of_ne hna (miss i).1⟩
    ⟨j, by have := (miss j).2; omega⟩ miss hs

/-- One certified row rules out an entire interval of largest denominators. -/
theorem gap_of_row_harmonic {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    {q r : ℕ} (hq : q.Prime) (hqbig : 137 < q) (hr : 0 < r)
    (hP : (2 * q ^ r + 1).Prime)
    (hlo : 2 * q ^ r + 1 ≤ s ⟨k-1, by omega⟩)
    (hhi : 5000000000 * s ⟨k-1, by omega⟩ ≤ 27182818283 * q ^ r) : 3 ≤ maxGap s := by
  let M := s ⟨k-1, by omega⟩
  let S := univ.image s
  have hM : ∀ i, s i ≤ M := fun i => hs.monotone (by change i.val ≤ k-1; omega)
  have hpos : ∀ n ∈ S, 0 < n := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact (Nat.zero_lt_one.trans hfirst).trans_le (hs.monotone (by exact Nat.zero_le i.val))
  have hmass : ∑ n ∈ S, 1 / (n : ℝ) = 1 := by
    unfold S
    rw [sum_image hs.injective.injOn]
    exact hsum
  have ht := Nat.le_self_pow hr.ne' q
  have hmax : ∀ n ∈ S, n ≤ M := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact hM i
  change 5000000000 * M ≤ 27182818283 * q ^ r at hhi
  have left := omit_top (b := 5) (H := 60) hpos hmass hq hr
    (by intro n hn; have := hmax n hn; omega)
    (by decide) (by decide)
    (lt_of_eq_of_lt (by decide : ∑ j ∈ Icc 1 5, 60 / j = 137) hqbig)
  have right := omit_top (b := 2) (H := 2) (e := 1) hpos hmass hP (by decide)
    (by intro n hn; have := hmax n hn; rw [pow_one]; omega)
    (by decide) (by decide)
    (lt_of_eq_of_lt (by decide : ∑ j ∈ Icc 1 2, 2 / j = 3) (by omega))
  apply gap_at_cut_harmonic hs hsum hM ⟨⟨k-1, by omega⟩, rfl⟩
    (by omega : 0 < 2 * q ^ r) hlo (by omega)
  intro i
  have hi : s i ∈ S := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  constructor
  · intro h
    exact left _ hi (by rw [h]; exact dvd_mul_left _ _)
  · intro h
    exact right _ hi (by rw [pow_one, h])

-- Keep the original 8/3 cut and 16/3 row interfaces for earlier certificates.
theorem first_le {S : Finset ℕ} {a M : ℕ} (ha : 0 < a) (ham : a ≤ M)
    (hM : ∀ n ∈ S, n ≤ M) (hsize : 3 * M ≤ 8 * a)
    (hs : ∑ n ∈ S, 1 / (n : ℝ) = 1) : ∃ n ∈ S, n ≤ a := by
  exact first_le_harmonic ha ham hM (by omega) hs

theorem gap_at_cut {k : ℕ} {s : Fin k → ℕ} {a M : ℕ}
    (hs : StrictMono s) (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (hM : ∀ i, s i ≤ M) (hlast : ∃ i, s i = M)
    (ha : 0 < a) (hbelow : a + 1 ≤ M) (hsize : 3 * M ≤ 8 * a)
    (miss : ∀ i, s i ≠ a ∧ s i ≠ a + 1) : 3 ≤ maxGap s := by
  exact gap_at_cut_harmonic hs hsum hM hlast ha hbelow (by omega) miss

theorem gap_of_row {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    {q r : ℕ} (hq : q.Prime) (hqbig : 137 < q) (hr : 0 < r)
    (hP : (2 * q ^ r + 1).Prime)
    (hlo : 2 * q ^ r + 1 ≤ s ⟨k-1, by omega⟩)
    (hhi : 3 * s ⟨k-1, by omega⟩ ≤ 16 * q ^ r) : 3 ≤ maxGap s := by
  exact gap_of_row_harmonic hk s hs hfirst hsum hq hqbig hr hP hlo (by omega)

/-- Four small parameters certify that a specific site is absent
whenever the largest denominator is at most B. -/
structure Rule where
  p : ℕ
  e : ℕ
  b : ℕ
  H : ℕ

abbrev Rule.cuts (r : Rule) (B n : ℕ) : Prop :=
  r.p.Prime ∧ 0 < r.e ∧ B < (r.b+1) * r.p ^ r.e ∧
  (∀ j ∈ Icc 1 r.b, j ∣ r.H) ∧ 0 < r.H ∧
  (∑ j ∈ Icc 1 r.b, r.H / j) < r.p ∧ r.p ^ r.e ∣ n

private theorem Rule.absent {r : Rule} {B n : ℕ} (h : r.cuts B n)
    {k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s) (hpos : ∀ i, 0 < s i)
    (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1) (hmax : ∀ i, s i ≤ B) :
    ∀ i, s i ≠ n := by
  obtain ⟨hp, he, hb, hH, hHpos, hsmall, hd⟩ := h
  have hpos' : ∀ n ∈ univ.image s, 0 < n := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact hpos i
  have hmass : ∑ n ∈ univ.image s, 1 / (n : ℝ) = 1 := by
    rw [sum_image hs.injective.injOn]
    exact hsum
  have hcap : ∀ m ∈ univ.image s, m < (r.b + 1) * r.p ^ r.e := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact (hmax i).trans_lt hb
  intro i hi
  exact omit_top hpos' hmass hp he hcap hH hHpos hsmall n
    (mem_image.mpr ⟨i, mem_univ _, hi⟩) hd

set_option maxRecDepth 4096 in
/-- A prefix requiring just one endpoint and nine pairs of rules. -/
theorem small_prefix {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (hhi : s ⟨k-1, by omega⟩ ≤ 738) : 3 ≤ maxGap s := by
  let j : Fin k := ⟨k-1, by omega⟩
  let M := s j
  change M ≤ 738 at hhi
  have hM : ∀ i, s i ≤ M := fun i => hs.monotone (by change i.val ≤ k-1; omega)
  have hpos : ∀ i, 0 < s i := fun i =>
    (Nat.zero_lt_one.trans hfirst).trans_le (hs.monotone (Nat.zero_le i.val))
  have usePair (B n : ℕ) (u v : Rule) (hlo : n+1 ≤ M) (hup : M ≤ B)
      (cert : 0 < n ∧ 3*B ≤ 8*n ∧ u.cuts B n ∧ v.cuts B (n+1)) :
      3 ≤ maxGap s := by
    obtain ⟨hn, hscale, hleft, hright⟩ := cert
    have hu : ∀ i, s i ≤ B := fun i => (hM i).trans hup
    exact gap_at_cut hs hsum hM ⟨j,rfl⟩ hn hlo (by omega)
      (fun i => ⟨Rule.absent hleft hs hpos hsum hu i, Rule.absent hright hs hpos hsum hu i⟩)
  by_cases h3 : M ≤ 3
  · have hlt : s ⟨0, by omega⟩ < M := hs (by change 0 < k-1; omega)
    have hcut : Rule.cuts ⟨3,1,1,1⟩ 3 3 := by decide
    exact (Rule.absent hcut hs hpos hsum (fun i => (hM i).trans h3) j
      (show M = 3 by omega)).elim
  by_cases h5 : M ≤ 5
  · exact usePair 5 3 ⟨3,1,1,1⟩ ⟨2,2,1,1⟩ (by omega) h5 (by decide)
  by_cases h7 : M ≤ 7
  · exact usePair 7 4 ⟨2,2,1,1⟩ ⟨5,1,2,2⟩ (by omega) h7 (by decide)
  by_cases h15 : M ≤ 15
  · exact usePair 15 7 ⟨7,1,2,2⟩ ⟨2,3,1,1⟩ (by omega) h15 (by decide)
  by_cases h20 : M ≤ 20
  · exact usePair 20 13 ⟨13,1,3,6⟩ ⟨7,1,2,2⟩ (by omega) h20 (by decide)
  by_cases h31 : M ≤ 31
  · exact usePair 31 16 ⟨2,4,1,1⟩ ⟨17,1,3,6⟩ (by omega) h31 (by decide)
  by_cases h63 : M ≤ 63
  · exact usePair 63 31 ⟨31,1,4,12⟩ ⟨2,5,1,1⟩ (by omega) h63 (by decide)
  by_cases h154 : M ≤ 154
  · exact usePair 154 61 ⟨61,1,4,12⟩ ⟨31,1,4,12⟩ (by omega) h154 (by decide)
  by_cases h304 : M ≤ 304
  · exact usePair 304 121 ⟨11,2,2,2⟩ ⟨61,1,4,12⟩ (by omega) h304 (by decide)
  exact usePair 738 277 ⟨277,1,6,60⟩ ⟨139,1,5,60⟩ (by omega) hhi (by decide)

#print axioms gap_of_row_harmonic
#print axioms small_prefix

end LocalGap287
