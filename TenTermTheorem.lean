module

public import BrowkinBrzezinski
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1 for the entire sequence

Factor each coordinate at a power of two as a power of two times an odd
integer. After removing the first coordinate, the nine exponents are
distinct. In each nonempty selection among those coordinates the term of
lowest exponent cannot be cancelled by the rest. The zero sum for the whole
tuple handles selections containing the first coordinate by complementation.
-/

set_option autoImplicit false
set_option warningAsError true

public section

open scoped BigOperators
open DiophantineQuality Filter

namespace BrowkinBrzezinski

/-- Exponents of two in the ten entries at t = 2^k, for k positive. -/
private def twoExponent (k : ℕ) : Fin 10 → ℕ :=
  ![0, 0, 16 + k * 27, 16 + k * 5, 16 + k * 15, 16 + k * 13, 16 + k * 11,
    10 + k * 5, 6 + k * 3, 2 + k]

private def oddFactor (t : ℤ) : Fin 10 → ℤ :=
  let A := t ^ 2 - 1
  ![(t+1)^27 * (t-1)^5, -((t-1)^27 * (t+1)^5), -1, 1, 11*A, 55*A^3,
    13*A^5, -(13*A^11), -(55*A^13), -(11*A^15)]

private theorem factor_at_power (k : ℕ) (i : Fin 10) :
    terms ((2 : ℤ) ^ k) i = 2 ^ twoExponent k i * oddFactor (2 ^ k) i := by
  fin_cases i <;> simp [terms, oddFactor, twoExponent, pow_add, pow_mul] <;> ring

private theorem factor_odd (t : ℤ) (he : Even t) (i : Fin 10) : Odd (oddFactor t i) := by
  have hp := he.add_odd (odd_one (α := ℤ))
  have hm := he.sub_odd (odd_one (α := ℤ))
  have ha : Odd (t ^ 2 - 1) := by
    rw [sq]
    exact (he.mul_right t).sub_odd odd_one
  fin_cases i <;> simp [oddFactor, Int.odd_mul, Int.odd_pow, hp, hm, ha] <;> decide

private theorem distinct_exponents (k : ℕ) (i j : Fin 10) (hi : i ≠ 0) (hj : j ≠ 0)
    (h : twoExponent (k+1) i = twoExponent (k+1) j) : i = j := by
  fin_cases i <;> fin_cases j <;> simp_all [twoExponent] <;> omega

private theorem subsum_away_from_first (k : ℕ) (s : Finset (Fin 10))
    (hne : s.Nonempty) (h0 : 0 ∉ s) : ∑ j ∈ s, terms ((2 : ℤ) ^ (k+1)) j ≠ 0 := by
  let t : ℤ := 2 ^ (k+1)
  let e := twoExponent (k+1)
  have he : Even t := by
    dsimp [t]
    rw [pow_succ, mul_comm]
    exact even_two_mul _
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image e hne
  have hd : (2 : ℤ) ^ (e i + 1) ∣ ∑ j ∈ s.erase i, terms t j := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
    have hlt : e i < e j := (hmin j hjs).lt_of_ne (by
      intro h
      exact hji (distinct_exponents k i j (fun h => h0 (h ▸ hi))
        (fun h => h0 (h ▸ hjs)) h).symm)
    rw [factor_at_power]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hlt) _
  intro hz
  have hs := s.sum_erase_add (fun j => terms t j) hi
  change ∑ j ∈ s, terms t j = 0 at hz
  rw [hz] at hs
  have hdiv : (2 : ℤ) ^ (e i + 1) ∣ terms t i := by
    have hneg : terms t i = -(∑ j ∈ s.erase i, terms t j) := by omega
    rwa [hneg, dvd_neg]
  rw [factor_at_power, pow_succ] at hdiv
  have htwo : (2 : ℤ) ∣ oddFactor t i :=
    (mul_dvd_mul_iff_left (pow_ne_zero (e i) (by decide : (2 : ℤ) ≠ 0))).mp hdiv
  exact (Int.not_even_iff_odd.mpr (factor_odd t he i)) (even_iff_two_dvd.mpr htwo)

/-- Every positive power of two yields an admissible ten-tuple. -/
theorem admissible_at_every_power (k : ℕ) : Admissible (terms ((2 : ℤ) ^ (k+1))) := by
  let t : ℤ := 2 ^ (k+1)
  have hproper (s : Finset (Fin 10)) (hne : s.Nonempty) (hs : s ≠ Finset.univ) :
      ∑ i ∈ s, terms t i ≠ 0 := by
    by_cases h0 : 0 ∈ s
    · have hcompl : sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hs)
      have hn := subsum_away_from_first k sᶜ hcompl (by simpa using h0)
      intro hz
      have h := Finset.sum_add_sum_compl s (terms t)
      rw [hz, zero_add, terms_sum] at h
      exact hn h
    · exact subsum_away_from_first k s hne h0
  refine ⟨?_, terms_sum t, terms_gcd_power k, hproper⟩
  intro i
  have hi : ({i} : Finset (Fin 10)) ≠ Finset.univ := by
    intro h
    have hcard := congrArg Finset.card h
    simp at hcard
  simpa using hproper {i} (Finset.singleton_nonempty i) hi

/-- The height estimate from the first coordinate, for every integer t ≥ 2. -/
private theorem height_bound_at (t : ℤ) (ht : 2 ≤ t) :
    (t : ℝ) ^ 32 / 32 ≤ (maxAbs (terms t) : ℝ) := by
  have hn : 0 ≤ t := by omega
  have h : t ^ 32 ≤ 32 * (maxAbs (terms t) : ℤ) := calc
    t ^ 32 = t ^ 27 * t ^ 5 := by ring
    _ ≤ (t+1) ^ 27 * (2*(t-1)) ^ 5 := by
      exact mul_le_mul (pow_le_pow_left₀ hn (by omega) 27)
        (pow_le_pow_left₀ hn (by omega) 5) (pow_nonneg hn 5) (by positivity)
    _ = 32 * terms t 0 := by
      change _ = 32 * ((t+1)^27 * (t-1)^5)
      ring
    _ ≤ 32 * (maxAbs (terms t) : ℤ) := by
      apply mul_le_mul_of_nonneg_left _ (by decide)
      exact (le_abs_self _).trans (by
        rw [← Int.natCast_natAbs]
        exact_mod_cast natAbs_le_maxAbs (terms t) 0)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
  rw [mul_comm]
  exact_mod_cast h

/-- The admissibility and both explicit bounds in Theorem 1 of the preprint. -/
theorem theorem_one (k : ℕ) (hk : 0 < k) :
    let t := (2 : ℤ) ^ k
    Admissible (terms t) ∧ (t : ℝ)^32 / 32 ≤ (maxAbs (terms t) : ℝ) ∧
      (productRadical (terms t) : ℝ) ≤ 1430 * ((t : ℝ)^2 - 1) := by
  let t := (2 : ℤ) ^ k
  have ht : 2 ≤ t := calc
    (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ t := pow_le_pow_right₀ (by decide) hk
  refine ⟨?_, height_bound_at t ht, ?_⟩
  · cases k with
    | zero => omega
    | succ j => exact admissible_at_every_power j
  · rw [productRadical_cast]
    exact_mod_cast radical_upper_power k ht

private theorem ratio_bound {t H R ε : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hε : 0 < ε) (hH : t^32 / 32 ≤ H) (hr : R ≤ 1430 * t^2) :
    t ^ (2 - 2*ε) / (32 * 1430 ^ (15+ε)) ≤ H / R ^ (15+ε) := by
  let p := 15 + ε
  have hp : 0 < p := by dsimp [p]; linarith
  calc
    t ^ (2 - 2*ε) / (32 * 1430 ^ p) =
        (t ^ (32 : ℝ) / t ^ (2*p)) / (32 * 1430 ^ p) := by
      rw [← Real.rpow_sub ht, show (32 : ℝ) - 2*p = 2 - 2*ε by dsimp [p]; ring]
    _ = (t^32 / 32) / ((1430 * t^2) ^ p) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1430) (sq_nonneg t),
        ← Real.rpow_natCast_mul ht.le 2 p]
      norm_num only [Nat.cast_ofNat, Real.rpow_ofNat]
      simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ H / R ^ p := div_le_div₀ ((by positivity : 0 ≤ t^32 / 32).trans hH) hH
      (Real.rpow_pos_of_pos hR p) (Real.rpow_le_rpow hR.le hr hp.le)

/-- Along all powers of two the height divided by R^(15+ε) tends to infinity
for each real 0 < ε < 1, exactly as asserted in Theorem 1. -/
theorem theorem_one_divergence (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k : ℕ =>
      let a := terms ((2 : ℤ)^k)
      (maxAbs a : ℝ) / (productRadical a : ℝ) ^ (15+ε)) atTop atTop := by
  let b := 2 - 2*ε
  have hb : 0 < b := by dsimp [b]; linarith
  have hg : Tendsto (fun k : ℕ => ((2 : ℝ)^k) ^ b / (32 * 1430 ^ (15+ε))) atTop atTop := by
    apply Tendsto.atTop_div_const (by positivity)
    simp_rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
    exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hb)
  apply tendsto_atTop_mono' atTop ?_ hg
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  let t := (2 : ℤ)^k
  obtain ⟨_, hh, hr⟩ := theorem_one k hk
  have hrpos : 0 < (productRadical (terms t) : ℝ) := by
    rw [productRadical_cast]
    exact_mod_cast Int.radical_pos (∏ i, terms t i)
  have ht : (0 : ℝ) < (t : ℝ) := by dsimp [t]; positivity
  have h := ratio_bound ht hrpos h0 hh (hr.trans (by linarith))
  simpa [t, b] using h

end BrowkinBrzezinski

#print axioms BrowkinBrzezinski.theorem_one
#print axioms BrowkinBrzezinski.theorem_one_divergence
