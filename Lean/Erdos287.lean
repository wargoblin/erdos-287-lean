import Through21995

/-!
# Erdős problem 287 for a bounded maximum

The gap and reciprocal sum are written explicitly below. The proof of
the bound lives in the imported modules. No existence of further rows
is assumed.
-/

open LocalGap287

/-- The exact endpoint from the last certified pair. -/
theorem finite287Exact :
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ 27182818283 * 14522891416637 ^ 503 / 5000000000 →
      3 ≤ Finset.univ.sup (fun i : Fin (k-1) =>
          s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩) := by
  exact certified

/-- A simpler power-of-two cutoff. -/
theorem finite287 :
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ 2 ^ 21995 →
      3 ≤ Finset.univ.sup (fun i : Fin (k-1) =>
          s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩) := by
  exact throughPower

#print axioms finite287Exact
#print axioms finite287
#print axioms certified
#check certified
