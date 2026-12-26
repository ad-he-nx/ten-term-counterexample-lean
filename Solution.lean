module

public import TenTermTheorem
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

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

open Filter BrowkinBrzezinski

namespace TenTerm

/-- Theorem 1. The ten entries are admissible and satisfy both explicit bounds. -/
theorem height_and_radical (k : ℕ) (hk : 0 < k) :
    let t := (2 : ℤ) ^ k
    Admissible (terms t) ∧ (t : ℝ)^32 / 32 ≤ (height (terms t) : ℝ) ∧
      (productRadical (terms t) : ℝ) ≤ 1430 * ((t : ℝ)^2 - 1) := by
  simpa only [height, DiophantineQuality.maxAbs_def] using theorem_one k hk

/-- Theorem 1. Divergence holds along the full sequence for every 0 < ε < 1. -/
theorem ratio_diverges (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k : ℕ =>
      let a := terms ((2 : ℤ)^k)
      (height a : ℝ) / (productRadical a : ℝ) ^ (15+ε)) atTop atTop := by
  simpa only [height, DiophantineQuality.maxAbs_def] using theorem_one_divergence ε h0 h1

/-- Equation (1) fails for every constant and every exponent 15 + ε with 0 < ε < 1. -/
theorem no_uniform_bound (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) (C : ℝ) :
    ∃ a : Fin 10 → ℤ, Admissible a ∧
      C * (productRadical a : ℝ) ^ (15 + ε) < (height a : ℝ) := by
  obtain ⟨k, hk, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((ratio_diverges ε h0 h1).eventually (eventually_gt_atTop (max C 0)))).exists
  let a := terms ((2 : ℤ)^k)
  refine ⟨a, (height_and_radical k hk).1, ?_⟩
  let r := (productRadical a : ℝ) ^ (15 + ε)
  change max C 0 < (height a : ℝ) / r at h
  have hp : 0 < r := by
    have hn : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    refine lt_of_le_of_ne hn ?_
    intro hzero
    rw [← hzero, div_zero] at h
    exact (not_lt_of_ge (le_max_right C 0)) h
  exact (lt_div_iff₀ hp).mp (lt_of_le_of_lt (le_max_left _ _) h)

/-- The limit superior over distinct admissible ten-tuples is at least 16. -/
theorem quality_lower_bound :
    (16 : ENNReal) ≤ quality (nConjectureTuples 10) := by
  simpa only [quality, nConjectureTuples, SSC, tupleQuality, height,
    DiophantineQuality.quality_def, DiophantineQuality.nConjectureTuples_def,
    DiophantineQuality.ssc_def, DiophantineQuality.tupleQuality_def,
    DiophantineQuality.maxAbs_def] using quality_at_least_sixteen

/-- The predicted value 2n − 5 equals 15 at n = 10. -/
theorem quality_prediction_fails :
    quality (nConjectureTuples 10) ≠ (15 : ENNReal) := by
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : (15 : ENNReal) < 16) quality_lower_bound)

end TenTerm
