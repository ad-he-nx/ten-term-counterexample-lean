module

public import PaperLib.NumberTheory.UnitEquation.NConjecture.Conjectures
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A ten-term disproof of the Browkin–Brzeziński n-conjecture

The ten signed integer polynomials come from equation (2) in Theorem 1.
The proof below specializes them at t = 2^(13k+1). All these powers of two
equal 2 modulo 8191, so a single finite residue computation proves the
proper-subsum condition for the entire subsequence.

The main theorems are not_workbook_conjecture, the negation of the uniform
height inequality, and not_paperLib_nConjecture_ten, the negation of the
pre-existing PaperLib quality conjecture at n = 10.
-/

set_option autoImplicit false
set_option warningAsError true

public section

open scoped BigOperators
open DiophantineQuality UniqueFactorizationMonoid Filter

namespace BrowkinBrzezinski

/-! ## The identity and admissibility -/

/-- The ten signed polynomials. Using a ring parameter lets the same definition
be evaluated in the integers and in a residue ring. -/
@[expose] def terms {R : Type*} [CommRing R] (t : R) : Fin 10 → R :=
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

/-- A power of two in the fixed congruence class. -/
@[expose] def parameter (k : ℕ) : ℤ := 2 ^ (13 * k + 1)

theorem terms_sum (t : ℤ) : ∑ i, terms t i = 0 := by
  simp [terms, Fin.sum_univ_succ]
  ring

private theorem map_terms {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) (i : Fin 10) :
    f (terms t i) = terms (f t) i := by
  fin_cases i <;> simp [terms, map_ofNat]

private theorem parameter_mod (k : ℕ) :
    (Int.castRingHom (ZMod 8191)) (parameter k) = 2 := by
  change (((2 : ℤ) ^ (13 * k + 1) : ℤ) : ZMod 8191) = 2
  have h : (2 : ZMod 8191) ^ 13 = 1 := by decide
  rw [Int.cast_pow, Int.cast_ofNat, pow_succ, pow_mul, h, one_pow, one_mul]

private def residues : Fin 10 → ZMod 8191 :=
  ![995, 7948, 8175, 256, 1056, 3689, 6318, 3231, 4925, 4362]

private theorem residues_at_two : terms (2 : ZMod 8191) = residues := by
  funext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The empty and full sets are the only subsets whose residue sum vanishes. -/
private theorem residue_certificate :
    ∀ s : Finset (Fin 10), ∑ i ∈ s, residues i = 0 → s = ∅ ∨ s = Finset.univ := by
  decide +kernel

theorem terms_subsum (k : ℕ) : SSC (terms (parameter k)) := by
  apply ssc_iff_eq_empty_or_eq_univ.mpr
  intro s hs
  have h := congrArg (Int.castRingHom (ZMod 8191)) hs
  simp only [map_sum, map_zero, map_terms, parameter_mod, residues_at_two] at h
  exact residue_certificate s h

theorem terms_gcd_power (k : ℕ) : Finset.univ.gcd (terms ((2 : ℤ) ^ (k + 1))) = 1 := by
  let t : ℤ := 2 ^ (k + 1)
  have he : Even t := by
    dsimp [t]
    rw [pow_succ, mul_comm]
    exact even_two_mul _
  have ho : Odd (terms t 0) := by
    change Odd (((t + 1) ^ 27) * ((t - 1) ^ 5))
    exact (he.add_odd odd_one).pow.mul (he.sub_odd odd_one).pow
  have hthird : terms t 2 = -(2 : ℤ) ^ (16 + (k + 1) * 27) := by
    change -(2 ^ 16 * ((2 : ℤ) ^ (k + 1)) ^ 27) = _
    rw [pow_add 2 16, pow_mul 2 (k + 1) 27]
  have hc : IsCoprime (terms t 0) (terms t 2) := by
    rw [hthird]
    exact ho.isCoprime_two.pow_right.neg_right
  have hu := hc.isUnit_of_dvd'
    (Finset.gcd_dvd (f := terms t) (Finset.mem_univ (0 : Fin 10)))
    (Finset.gcd_dvd (f := terms t) (Finset.mem_univ (2 : Fin 10)))
  rw [← Finset.normalize_gcd, normalize_eq_one.mpr hu]

theorem terms_gcd (k : ℕ) : Finset.univ.gcd (terms (parameter k)) = 1 :=
  terms_gcd_power (13 * k)

theorem terms_mem (k : ℕ) : terms (parameter k) ∈ nConjectureTuples 10 :=
  mem_nConjectureTuples_iff.mpr ⟨terms_sum _, terms_subsum k, terms_gcd k⟩

/-! ## The height and radical estimates -/

theorem parameter_lower (k : ℕ) : (k : ℤ) + 2 ≤ parameter k := by
  induction k with
  | zero => norm_num [parameter]
  | succ k ih =>
    have step : parameter (k + 1) = parameter k * 8192 := by
      unfold parameter
      rw [show 13 * (k + 1) + 1 = (13 * k + 1) + 13 by omega, pow_add]
      norm_num
    rw [step, Nat.cast_succ]
    omega

/-- An elementary real scale for which the height is at least the 32nd power. -/
@[expose] def scale (k : ℕ) : ℝ := ((parameter k - 1 : ℤ) : ℝ)

theorem scale_pos (k : ℕ) : 0 < scale k := by
  have h := parameter_lower k
  unfold scale
  exact_mod_cast (by omega : (0 : ℤ) < parameter k - 1)

theorem scale_tendsto : Tendsto scale atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with k hk
  have h := parameter_lower k
  have hks : (k : ℝ) ≤ scale k := by
    unfold scale
    exact_mod_cast (by omega : (k : ℤ) ≤ parameter k - 1)
  exact hN.le.trans ((by exact_mod_cast hk : (N : ℝ) ≤ k).trans hks)

theorem height_lower (k : ℕ) :
    scale k ^ 32 ≤ (maxAbs (terms (parameter k)) : ℝ) := by
  let t := parameter k
  have ht : 2 ≤ t := by
    dsimp [t]
    have h := parameter_lower k
    omega
  have h : (t - 1) ^ 32 ≤ (maxAbs (terms t) : ℤ) := calc
    (t - 1) ^ 32 = (t - 1) ^ 27 * (t - 1) ^ 5 := by ring
    _ ≤ (t + 1) ^ 27 * (t - 1) ^ 5 := by
      have hnon : 0 ≤ t - 1 := by omega
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnon (by omega) 27) (pow_nonneg hnon 5)
    _ = terms t 0 := rfl
    _ ≤ |terms t 0| := le_abs_self _
    _ = ((terms t 0).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    _ ≤ (maxAbs (terms t) : ℤ) := by exact_mod_cast natAbs_le_maxAbs (terms t) 0
  unfold scale
  exact_mod_cast h

/-- Exact signed product, before restricting the parameter to powers of two. -/
theorem terms_product (t : ℤ) :
    (∏ i, terms t i) =
      -(2 ^ 98 * 5 ^ 2 * 11 ^ 4 * 13 ^ 2 * t ^ 80 * (t ^ 2 - 1) ^ 80) := by
  simp [terms, Fin.prod_univ_succ]
  simp only [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]
  generalize t - 1 = u
  generalize t + 1 = v
  ring

private theorem radical_power_bound (p : ℤ) (hp : 0 < p) (e : ℕ) (he : e ≠ 0) :
    radical (p ^ e) ≤ p := by
  rw [radical_pow p he]
  simpa only [Int.natCast_natAbs, abs_of_pos hp] using Int.radical_le_natAbs hp.ne'

private theorem radical_mul_bound {a b A B : ℤ} (ha : radical a ≤ A) (hb : radical b ≤ B) :
    radical (a * b) ≤ A * B :=
  (Int.radical_mul_le a b).trans
    (mul_le_mul ha hb (Int.radical_pos b).le ((Int.radical_pos a).le.trans ha))

theorem radical_upper_power (k : ℕ) (ht : 2 ≤ (2 : ℤ) ^ k) :
    radical (∏ i, terms ((2 : ℤ) ^ k) i) ≤ 1430 * (((2 : ℤ) ^ k) ^ 2 - 1) := by
  let t : ℤ := 2 ^ k
  let m := 98 + k * 80
  let a := t ^ 2 - 1
  change 2 ≤ t at ht
  have ha : 0 < a := by
    dsimp [a]
    nlinarith [sq_nonneg (t - 2)]
  have he : m ≠ 0 := by
    dsimp [m]
    omega
  have hpow : (2 : ℤ) ^ m = 2 ^ 98 * t ^ 80 := by
    rw [show m = 98 + k * 80 from rfl, pow_add, pow_mul]
  have hprod : (∏ i, terms t i) =
      -(2 ^ m * 5 ^ 2 * 11 ^ 4 * 13 ^ 2 * a ^ 80) := by
    rw [terms_product, hpow]
    dsimp [a]
    ring
  rw [hprod, UniqueFactorizationDomain.radical_neg]
  have h2 := radical_power_bound 2 (by decide) m he
  have h5 := radical_power_bound 5 (by decide) 2 (by decide)
  have h11 := radical_power_bound 11 (by decide) 4 (by decide)
  have h13 := radical_power_bound 13 (by decide) 2 (by decide)
  have hA := radical_power_bound a ha 80 (by decide)
  exact radical_mul_bound (radical_mul_bound (radical_mul_bound (radical_mul_bound h2 h5) h11) h13) hA

theorem radical_upper_int (k : ℕ) :
    radical (∏ i, terms (parameter k) i) ≤ 1430 * (parameter k ^ 2 - 1) := by
  apply radical_upper_power
  have h := parameter_lower k
  change 2 ≤ parameter k
  omega

theorem radical_upper (k : ℕ) :
    ((radical (∏ i, terms (parameter k) i) : ℤ) : ℝ) ≤ 4290 * scale k ^ 2 := by
  have h := parameter_lower k
  have ht : 2 ≤ parameter k := by omega
  have hi : radical (∏ i, terms (parameter k) i) ≤ 4290 * (parameter k - 1) ^ 2 :=
    (radical_upper_int k).trans (by
      nlinarith [mul_nonneg (show 0 ≤ parameter k - 2 by omega) (show 0 ≤ parameter k - 1 by omega)])
  unfold scale
  exact_mod_cast hi

theorem product_large (k : ℕ) : 1 < (∏ i, terms (parameter k) i).natAbs := by
  have hn : (∏ i, terms (parameter k) i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (terms_subsum k).entry_ne_zero (by decide) i
  have he : (2 : ℤ) ∣ terms (parameter k) 2 := by
    change 2 ∣ -(2 ^ 16 * parameter k ^ 27)
    exact ⟨-(2 ^ 15 * parameter k ^ 27), by ring⟩
  have hd := he.trans (Finset.dvd_prod_of_mem (terms (parameter k)) (Finset.mem_univ _))
  exact lt_of_lt_of_le (by decide : 1 < 2)
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))

/-! ## The two formulations of the conjecture -/

/-- Product of the distinct primes dividing the absolute coordinate product. -/
@[expose] def productRadical {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  ∏ p ∈ (∏ i, a i).natAbs.primeFactors, p

/-- The nonzero-coordinate, zero-sum, collective-gcd, and proper-subsum
hypotheses of the integer n-conjecture. -/
@[expose] def Admissible {n : ℕ} (a : Fin n → ℤ) : Prop :=
  (∀ i, a i ≠ 0) ∧ (∑ i, a i) = 0 ∧ Finset.univ.gcd a = 1 ∧
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0

/-- The universal upper bound with a real exponent and a positive constant
depending only on the arity and epsilon. Here maxAbs is the maximum of the
absolute values of all coordinates. -/
@[expose] def WorkbookConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ a : Fin n → ℤ, Admissible a →
      (maxAbs a : ℝ) ≤ C * (productRadical a : ℝ) ^ (2 * (n : ℝ) - 5 + ε)

theorem terms_admissible (k : ℕ) : Admissible (terms (parameter k)) := by
  refine ⟨(terms_subsum k).entry_ne_zero (by decide), terms_sum _, terms_gcd k, ?_⟩
  intro s hne hproper
  apply (ssc_def _).mp (terms_subsum k) s hne
  exact Finset.nonempty_iff_ne_empty.mpr (by simpa using hproper)

theorem productRadical_cast {n : ℕ} (a : Fin n → ℤ) :
    (productRadical a : ℝ) = ((radical (∏ i, a i) : ℤ) : ℝ) := by
  have h : (productRadical a : ℤ) = radical (∏ i, a i) := by
    simp [Int.radical_eq_prod_primeFactors, productRadical]
  exact_mod_cast h

/-- For every positive proposed constant the family contains a counterexample
at the fixed positive epsilon 1/2. -/
theorem counterexample_exceeds (C : ℝ) (hC : 0 < C) :
    ∃ a : Fin 10 → ℤ, Admissible a ∧
      C * (productRadical a : ℝ) ^ (31 / 2 : ℝ) < (maxAbs a : ℝ) := by
  obtain ⟨k, hk⟩ :=
    (tendsto_atTop.mp scale_tendsto (C * (4290 : ℝ) ^ (31 / 2 : ℝ) + 1)).exists
  refine ⟨terms (parameter k), terms_admissible k, ?_⟩
  let x := scale k
  have hx : 0 < x := scale_pos k
  have hlarge : C * (4290 : ℝ) ^ (31 / 2 : ℝ) < x := by
    dsimp [x]
    linarith
  have hr : (productRadical (terms (parameter k)) : ℝ) ≤ 4290 * x ^ 2 := by
    rw [productRadical_cast]
    exact radical_upper k
  have hpow : (x ^ (2 : ℕ)) ^ (31 / 2 : ℝ) = x ^ (31 : ℕ) := by
    calc
      _ = (x ^ (2 : ℝ)) ^ (31 / 2 : ℝ) := by rw [Real.rpow_two]
      _ = x ^ ((2 : ℝ) * (31 / 2)) := (Real.rpow_mul hx.le _ _).symm
      _ = _ := by norm_num
  calc
    C * (productRadical (terms (parameter k)) : ℝ) ^ (31 / 2 : ℝ) ≤
        C * (4290 * x ^ 2) ^ (31 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr (by norm_num)) hC.le
    _ = (C * (4290 : ℝ) ^ (31 / 2 : ℝ)) * x ^ 31 := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4290) (sq_nonneg x), hpow, mul_assoc]
    _ < x * x ^ 31 := mul_lt_mul_of_pos_right hlarge (pow_pos hx _)
    _ = x ^ 32 := by ring
    _ ≤ _ := height_lower k

/-- The uniform height conjecture fails. -/
theorem not_workbook_conjecture : ¬ WorkbookConjecture := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 10 (by decide) (1 / 2) (by norm_num)
  obtain ⟨a, ha, hbad⟩ := counterexample_exceeds C hC
  have hupper := hbound a ha
  norm_num at hupper hbad
  exact (not_lt_of_ge hupper) hbad

/-- The cofinite set quality of PaperLib's admissible ten-tuples is at least 16. -/
theorem quality_at_least_sixteen : (16 : ENNReal) ≤ quality (nConjectureTuples 10) := by
  have h := div_le_quality_of_seq_bound (fun k => terms (parameter k)) scale scale_tendsto
    (c := 32) (d := 2) (C := 4290) (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall terms_mem) (Eventually.of_forall product_large)
    (Eventually.of_forall (fun k => by simpa using height_lower k))
    (Eventually.of_forall (fun k => by simpa using radical_upper k))
  norm_num at h
  exact h

/-- PaperLib's proposed quality at n = 10 is 15. -/
theorem not_paperLib_nConjecture_ten : ¬ DiophantineQuality.NConjecture 10 := by
  intro h
  have h16 := quality_at_least_sixteen
  rw [(nConjecture_def 10).mp h] at h16
  norm_num at h16

end BrowkinBrzezinski

#print axioms BrowkinBrzezinski.counterexample_exceeds
#print axioms BrowkinBrzezinski.not_workbook_conjecture
#print axioms BrowkinBrzezinski.quality_at_least_sixteen
#print axioms BrowkinBrzezinski.not_paperLib_nConjecture_ten
