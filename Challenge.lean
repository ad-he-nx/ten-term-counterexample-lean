module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort

/-!
# A ten-term counterexample to the Browkin–Brzeziński n-conjecture

The formulas for height, quality and the set of tuples below agree with
PaperLib, NumberTheory.UnitEquation.NConjecture (Quality, Subsum and Conjectures).
The parameter in equation (2) is t = 2^k with k positive.
-/

@[expose] public section

open UniqueFactorizationMonoid

namespace TenTerm

/-- The largest absolute value of a coordinate. -/
def height {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ (a i).natAbs

/-- The logarithm of the height divided by the logarithm of the radical. -/
noncomputable def tupleQuality {n : ℕ} (a : Fin n → ℤ) : ENNReal :=
  ENNReal.ofReal
    (Real.log (height a) / Real.log (radical (∏ i, a i) : ℤ))

/-- The infimum of thresholds exceeded by only finitely many distinct tuples. -/
noncomputable def quality {n : ℕ} (A : Set (Fin n → ℤ)) : ENNReal :=
  sInf {q : ENNReal | {a ∈ A | q < tupleQuality a}.Finite}

/-- No nonempty proper subset of the coordinates has sum zero. -/
def SSC {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ b : Finset (Fin n), b.Nonempty → bᶜ.Nonempty → ∑ i ∈ b, a i ≠ 0

/-- Primitive zero-sum tuples with no vanishing proper subsum.
For n = 10 the singleton conditions exclude all zero entries. -/
def nConjectureTuples (n : ℕ) : Set (Fin n → ℤ) :=
  {a | ∑ i, a i = 0 ∧ SSC a ∧ Finset.univ.gcd a = 1}

end TenTerm

namespace BrowkinBrzezinski

/-- The ten signed polynomials. Using a ring parameter lets the same definition
be evaluated in the integers and in a residue ring. -/
def terms {R : Type*} [CommRing R] (t : R) : Fin 10 → R :=
  let a := t ^ 2 - 1
  ![(t + 1) ^ 27 * (t - 1) ^ 5,
    -((t - 1) ^ 27 * (t + 1) ^ 5),
    -(2 ^ 16 * t ^ 27), 2 ^ 16 * t ^ 5,
    11 * 2 ^ 16 * t ^ 15 * a,
    55 * 2 ^ 16 * t ^ 13 * a ^ 3,
    13 * 2 ^ 16 * t ^ 11 * a ^ 5,
    -(13 * 2 ^ 10 * t ^ 5 * a ^ 11),
    -(55 * 2 ^ 6 * t ^ 3 * a ^ 13),
    -(11 * 2 ^ 2 * t * a ^ 15)]

/-- Product of the distinct primes dividing the absolute coordinate product. -/
def productRadical {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  ∏ p ∈ (∏ i, a i).natAbs.primeFactors, p

/-- The nonzero-coordinate, zero-sum, collective-gcd, and proper-subsum
hypotheses of the integer n-conjecture. -/
def Admissible {n : ℕ} (a : Fin n → ℤ) : Prop :=
  (∀ i, a i ≠ 0) ∧ (∑ i, a i) = 0 ∧ Finset.univ.gcd a = 1 ∧
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0

end BrowkinBrzezinski

open Filter BrowkinBrzezinski

namespace TenTerm

/-- Theorem 1. The ten entries are admissible and satisfy both explicit bounds. -/
theorem height_and_radical (k : ℕ) (hk : 0 < k) :
    let t := (2 : ℤ) ^ k
    Admissible (terms t) ∧ (t : ℝ)^32 / 32 ≤ (height (terms t) : ℝ) ∧
      (productRadical (terms t) : ℝ) ≤ 1430 * ((t : ℝ)^2 - 1) := by
  sorry

/-- Theorem 1. Divergence holds along the full sequence for every 0 < ε < 1. -/
theorem ratio_diverges (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k : ℕ =>
      let a := terms ((2 : ℤ)^k)
      (height a : ℝ) / (productRadical a : ℝ) ^ (15+ε)) atTop atTop := by
  sorry

/-- Equation (1) fails for every constant and every exponent 15 + ε with 0 < ε < 1. -/
theorem no_uniform_bound (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) (C : ℝ) :
    ∃ a : Fin 10 → ℤ, Admissible a ∧
      C * (productRadical a : ℝ) ^ (15 + ε) < (height a : ℝ) := by
  sorry

/-- The limit superior over distinct admissible ten-tuples is at least 16. -/
theorem quality_lower_bound :
    (16 : ENNReal) ≤ quality (nConjectureTuples 10) := by
  sorry

/-- The predicted value 2n − 5 equals 15 at n = 10. -/
theorem quality_prediction_fails :
    quality (nConjectureTuples 10) ≠ (15 : ENNReal) := by
  sorry

end TenTerm
