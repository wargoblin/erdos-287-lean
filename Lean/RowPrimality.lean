module

public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Primality certificates for P = 2 q^r + 1

Use the Lucas test with base 2 or -2. Only one long modular
exponentiation is required, and no factorization of P.
-/

namespace LocalGap287

def bits (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, n => ((bits b m t (n / 2)) ^ 2 * b ^ (n % 2)) % m

def iterQ (q m : ℕ) : ℕ → ℕ
  | 0 => 4
  | t+1 => bits (iterQ q m t) m 44 q

def largeCheck (q r : ℕ) : Bool :=
  let m := 2 * q ^ r + 1
  let z := iterQ q m (r - 1)
  z != 1 && bits z m 44 q == 1

theorem bits_cast (b m t n : ℕ) (h : n < 2 ^ t) :
    (bits b m t n : ZMod m) = (b : ZMod m) ^ n := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by simp at h; omega
    simp [bits, this]
  | succ t ih =>
    rw [pow_succ] at h
    have hh : n / 2 < 2 ^ t := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h
    rw [bits, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hh, Nat.cast_pow,
        ← pow_mul, ← pow_add]
    congr 1
    omega

theorem iterQ_cast {q : ℕ} (hq : q < 2 ^ 44) (m r : ℕ) :
    (iterQ q m r : ZMod m) = (2 : ZMod m) ^ (2 * q ^ r) := by
  induction r with
  | zero => norm_num [iterQ]
  | succ r ih =>
    rw [iterQ, bits_cast _ _ _ _ hq, ih, ← pow_mul, pow_succ q, mul_assoc]

theorem iterQ_lt {q m r : ℕ} (hm : 4 < m) : iterQ q m r < m := by
  cases r with
  | zero => exact hm
  | succ t =>
    rw [iterQ]
    change bits _ _ (43 + 1) _ < _
    rw [bits]
    exact Nat.mod_lt _ (by omega)

/-- For odd q, one of ±2 has maximal order as soon as the q-part
of the order is full and the Fermat check holds. -/
theorem lucas_pair {q t : ℕ} (t0 : 0 < t)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ t → p = q) (hodd : Odd t)
    (hfer : (2 : ZMod (2*t+1)) ^ (2*t) = 1)
    (hord : (2 : ZMod (2*t+1)) ^ (2*(t/q)) ≠ 1)
    (hd : q ∣ t) : (2*t+1).Prime := by
  let m := 2*t+1
  have : Fact (2 < m) := ⟨by unfold m; omega⟩
  have half : ∃ a : ZMod m, a ^ (2*t) = 1 ∧ a ^ t ≠ 1 ∧ a ^ (2*(t/q)) ≠ 1 := by
    by_cases h : (2 : ZMod m) ^ t = 1
    · refine ⟨-2, ?_, ?_, ?_⟩
      · rw [Even.neg_pow (even_two_mul t)]
        exact hfer
      · rw [Odd.neg_pow hodd, h]
        exact ZMod.neg_one_ne_one
      · rw [Even.neg_pow (even_two_mul (t/q))]
        exact hord
    exact ⟨2,hfer,h,hord⟩
  obtain ⟨a, ha, ht, hq'⟩ := half
  apply lucas_primality (2*t+1) a (by simpa using ha)
  intro p hp hpd
  rw [Nat.add_sub_cancel] at hpd ⊢
  rcases hp.dvd_mul.mp hpd with h2 | htp
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    simpa using ht
  · rw [hdiv p hp htp, Nat.mul_div_assoc 2 hd]
    exact hq'

theorem largeCheck_prime {q r : ℕ} (hq : q.Prime) (hqlo : 137 < q)
    (hqhi : q < 2^44) (hr : 0 < r) (hc : largeCheck q r = true) :
    (2 * q ^ r + 1).Prime := by
  let m := 2 * q ^ r + 1
  have ht := Nat.le_self_pow hr.ne' q
  have hm : 4 < m := by unfold m; omega
  have hm1 : 1 < 2 * q ^ r + 1 := by omega
  let z := iterQ q m (r - 1)
  have hz : z < m := iterQ_lt hm
  have hz' : (z : ZMod m) = (2 : ZMod m) ^ (2 * q ^ (r - 1)) := iterQ_cast hqhi m _
  have hx : z ≠ 1 ∧ bits z m 44 q = 1 := by simpa [largeCheck, z, m] using hc
  have hc' : (z : ZMod m) ≠ 1 := by
    intro heq
    have heq' : z % m = 1 % m := (ZMod.natCast_eq_natCast_iff' z 1 m).mp (by simpa using heq)
    rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt (by omega : 1 < m)] at heq'
    exact hx.1 heq'
  have hf : (z : ZMod m) ^ q = 1 := by
    rw [← bits_cast z m 44 q hqhi, hx.2, Nat.cast_one]
  rw [hz', ← pow_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr] at hf
  have hh : Odd q := hq.eq_two_or_odd'.resolve_left (by omega)
  apply lucas_pair (by omega) _ hh.pow hf _ (dvd_pow_self q hr.ne')
  · intro p hp hpd
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpd)
  · have hqdiv : q ^ r / q = q ^ (r-1) := by
      have hh' : q ^ r = q ^ (r-1) * q := by rw [← pow_succ, Nat.sub_add_cancel hr]
      rw [hh', Nat.mul_div_cancel _ hq.pos]
    rw [hqdiv]
    rwa [hz'] at hc'

#print axioms largeCheck_prime

/-- A list of prime powers whose bases carry their own Lucas proofs. -/
inductive Factors where
  | one
  | more (p a e : ℕ) (proofs rest : Factors)

def Factors.value : Factors → ℕ
  | .one => 1
  | .more p _ e _ tail => p ^ e * tail.value

abbrev Root (n a : ℕ) (f : Factors) : Prop :=
  1 < n ∧ n < 2 ^ 44 ∧ f.value = n-1 ∧ bits a n 44 (n-1) = 1

def tests (n a : ℕ) : Factors → Bool
  | .one => true
  | .more p g _ sub tail =>
    decide (bits a n 44 ((n-1)/p) ≠ 1 ∧ Root p g sub ∧
            tests p g sub = true ∧ tests n a tail = true)

private theorem tests_sound {n a : ℕ} (hn : 1 < n) (hn' : n < 2^44)
    (f : Factors) (ok : tests n a f = true) :
    ∀ p : ℕ, p.Prime → p ∣ f.value → (a : ZMod n) ^ ((n-1)/p) ≠ 1 := by
  induction f generalizing n a with
  | one =>
    intro p hp hpd
    exact (hp.not_dvd_one hpd).elim
  | more q g e sub tail ih₁ ih₂ =>
    rw [tests, decide_eq_true_eq] at ok
    obtain ⟨hpow, ⟨hq, hq', hsum, hfer⟩, hsub, hrest⟩ := ok
    have hprime : q.Prime := by
      apply lucas_primality q (g : ZMod q)
      · rw [← bits_cast g q 44 (q-1) (by omega), hfer, Nat.cast_one]
      intro p hp hd
      exact ih₁ hq hq' hsub p hp (by rw [hsum]; exact hd)
    intro p hp hpd
    rw [Factors.value] at hpd
    rcases hp.dvd_mul.mp hpd with h | h
    · have hpq := (Nat.prime_dvd_prime_iff_eq hp hprime).mp (hp.dvd_of_dvd_pow h)
      subst p
      let x := (n-1)/q
      have hx : x < 2^44 := (Nat.div_le_self _ _).trans_lt (by omega)
      have hlt : bits a n 44 x < n := by
        change bits _ _ (43 + 1) _ < _
        rw [bits]
        exact Nat.mod_lt _ (by omega)
      intro heq
      have hcast : (bits a n 44 x : ZMod n) = ↑(1:ℕ) := by
        rw [bits_cast _ _ _ _ hx, Nat.cast_one]
        exact heq
      have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hn] at he
      exact hpow he
    exact ih₂ hn hn' hrest p hp h

theorem smallCheck_prime {n a : ℕ} {f : Factors}
    (h : Root n a f) (ht : tests n a f = true) : n.Prime := by
  obtain ⟨hn, hn', hsum, hfer⟩ := h
  apply lucas_primality n (a : ZMod n)
  · rw [← bits_cast a n 44 (n-1) (by omega), hfer, Nat.cast_one]
  intro p hp hd
  exact tests_sound hn hn' f ht p hp (by rw [hsum]; exact hd)

#print axioms smallCheck_prime

end LocalGap287
