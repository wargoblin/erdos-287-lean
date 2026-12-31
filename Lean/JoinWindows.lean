import LocalGap
import RowPrimality

/-!
# Joining certified prime-power windows

The lower endpoint of `Window A B` is open. Consecutive windows with
a common endpoint therefore compose with no extra gap assumption.
-/

namespace LocalGap287

def Window (A B : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    A < s ⟨k-1, by omega⟩ → s ⟨k-1, by omega⟩ ≤ B → 3 ≤ maxGap s

theorem Window.join {A B C : ℕ} (u : Window A B) (v : Window B C) : Window A C := by
  intro k hk s hmono ha hsum h₁ h₂
  rcases le_or_gt (s ⟨k-1, by omega⟩) B with h | h
  · exact u k hk s hmono ha hsum h₁ h
  exact v k hk s hmono ha hsum h h₂

theorem start : Window 0 738 := by
  intro k hk s hmono ha hsum _ hmax
  exact small_prefix hk s hmono ha hsum hmax

structure Row where
  q : ℕ
  r : ℕ
  a : ℕ
  f : Factors

def covers (A B : ℕ) : List Row → Bool
  | [] => decide (B ≤ A)
  | w :: tail =>
    decide (137 < w.q ∧ 0 < w.r ∧ 2 * w.q ^ w.r ≤ A ∧
            Root w.q w.a w.f ∧ tests w.q w.a w.f = true ∧ largeCheck w.q w.r = true) &&
      covers (27182818283 * w.q ^ w.r / 5000000000) B tail

theorem covers_sound {A B : ℕ} (rows : List Row)
    (hc : covers A B rows = true) : Window A B := by
  induction rows generalizing A with
  | nil =>
    rw [covers, decide_eq_true_eq] at hc
    intro k hk s hmono ha hsum h₁ h₂
    exact (h₁.not_ge (h₂.trans hc)).elim
  | cons w tail ih =>
    rw [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hqbig, hr, hjoin, hroot, ht, hpow⟩, htail⟩ := hc
    have hq := smallCheck_prime hroot ht
    have hP := largeCheck_prime hq hqbig hroot.2.1 hr hpow
    refine Window.join ?_ (ih htail)
    intro k hk s hmono ha hsum h₁ h₂
    exact gap_of_row_harmonic hk s hmono ha hsum hq hqbig hr hP (by omega) (by omega)

def BoundedQuestion (B : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    s ⟨k-1, by omega⟩ ≤ B → 3 ≤ maxGap s

theorem finish {B : ℕ} (h : Window 0 B) : BoundedQuestion B := by
  intro k hk s hmono ha hsum hmax
  exact h k hk s hmono ha hsum
    ((Nat.zero_lt_one.trans ha).trans_le (hmono.monotone (Nat.zero_le _))) hmax

#print axioms covers_sound
#print axioms start
#print axioms finish

end LocalGap287
