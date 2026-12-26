module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Height, radical bounds and the sequence criterion

Selected declarations from Google DeepMind's PaperLib, licensed under Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/PaperLib/NumberTheory/UnitEquation/NConjecture/Quality.lean

This excerpt omits results unrelated to the ten-term bound.
The retained definitions and proofs are unchanged. See THIRD-PARTY-NOTICES.txt.
-/

public section

open UniqueFactorizationMonoid

namespace Int

/-- For every nonzero integer $z \in \mathbb{Z}$, $\mathrm{rad}(z) \le |z|$. -/
theorem radical_le_natAbs {z : ℤ} (hz : z ≠ 0) : radical z ≤ z.natAbs := by
  rw [← radical_natAbs_eq_radical, Nat.cast_le]
  exact Nat.radical_le_self_iff.mpr (natAbs_ne_zero.mpr hz)

/-- Submultiplicativity of the integer radical:
$\mathrm{rad}(u v) \le \mathrm{rad}(u)\,\mathrm{rad}(v)$ for all $u, v \in \mathbb{Z}$. -/
theorem radical_mul_le (u v : ℤ) : radical (u * v) ≤ radical u * radical v :=
  le_of_dvd (mul_pos (radical_pos u) (radical_pos v)) radical_mul_dvd

end Int

namespace DiophantineQuality

/-! ### Maximum coordinate absolute value -/

/-- The maximum coordinate absolute value $M(a) = \sup_{i} |a_i| \in \mathbb{N}$ of an integer
$n$-tuple $a \in \mathbb{Z}^n$, equal to $0$ when $n = 0$. -/
def maxAbs {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ (a i).natAbs

/-- Definitional expansion of `DiophantineQuality.maxAbs`. -/
theorem maxAbs_def {n : ℕ} (a : Fin n → ℤ) :
    maxAbs a = Finset.univ.sup fun i ↦ (a i).natAbs := by
  rfl

/-- Every coordinate's absolute value is bounded above by `maxAbs a`. -/
theorem natAbs_le_maxAbs {n : ℕ} (a : Fin n → ℤ) (i : Fin n) : (a i).natAbs ≤ maxAbs a :=
  Finset.le_sup (f := fun j ↦ (a j).natAbs) (Finset.mem_univ i)

/-! ### Tuple quality -/

/-- The quality $q(a) \in [0, \infty]$ of an integer $n$-tuple $a \in \mathbb{Z}^n$, given by
$\log M(a) / \log \mathrm{rad}(\prod_i a_i)$ when $|\prod_i a_i| > 1$ and $0$ when
$|\prod_i a_i| \le 1$. -/
noncomputable def tupleQuality {n : ℕ} (a : Fin n → ℤ) : ENNReal :=
  ENNReal.ofReal
    (Real.log (maxAbs a) / Real.log (radical (∏ i, a i) : ℤ))

/-- Definitional expansion of `DiophantineQuality.tupleQuality`. -/
theorem tupleQuality_def {n : ℕ} (a : Fin n → ℤ) :
    tupleQuality a = ENNReal.ofReal
      (Real.log (maxAbs a) / Real.log (radical (∏ i, a i) : ℤ)) := by
  rfl

/-! ### Set quality and cofinite limit superior -/

/-- The set quality $\mathrm{quality}(A) \in [0, \infty]$ of a subset $A \subseteq \mathbb{Z}^n$,
defined as the infimum of all thresholds $q \in [0, \infty]$ for which only finitely many tuples
$a \in A$ satisfy $q(a) > q$. -/
noncomputable def quality {n : ℕ} (A : Set (Fin n → ℤ)) : ENNReal :=
  sInf {q : ENNReal | {a ∈ A | q < tupleQuality a}.Finite}

/-- Definitional expansion of `DiophantineQuality.quality`. -/
theorem quality_def {n : ℕ} (A : Set (Fin n → ℤ)) :
    quality A = sInf {q : ENNReal | {a ∈ A | q < tupleQuality a}.Finite} := by
  rfl

/-- Lower-bound criterion for set quality: if infinitely many $a \in A$ satisfy $r < q(a)$ for
every $r < q$, then $q \le \mathrm{quality}(A)$. -/
theorem le_quality_of_infinite_gt {n : ℕ} {A : Set (Fin n → ℤ)} {q : ENNReal}
    (h : ∀ r < q, {a ∈ A | r < tupleQuality a}.Infinite) : q ≤ quality A :=
  le_sInf fun r hr ↦ not_lt.mp fun hrq ↦ h r hrq hr

/-! ### Asymptotic polynomial-degree sequence criterion -/

/-- Asymptotic polynomial-degree sequence criterion: if $(a^{(k)})_{k \ge 0}$ is a sequence in
$\mathbb{Z}^n$ eventually lying in $A$ with $|\prod_i a^{(k)}_i| > 1$, $M(a^{(k)}) \ge x_k^c$, and
$\mathrm{rad}(\prod_i a^{(k)}_i) \le C x_k^d$ for constants $c, d, C > 0$ along a real sequence
$x_k \to +\infty$, then $\mathrm{quality}(A) \ge c / d$. -/
theorem div_le_quality_of_seq_bound {n : ℕ} {A : Set (Fin n → ℤ)}
    (a : ℕ → Fin n → ℤ) (x : ℕ → ℝ) (hx : Filter.Tendsto x Filter.atTop Filter.atTop)
    {c d C : ℝ} (hc : 0 < c) (hd : 0 < d) (hC : 0 < C)
    (hmem : ∀ᶠ k in Filter.atTop, a k ∈ A)
    (hprod : ∀ᶠ k in Filter.atTop, 1 < (∏ i, a k i).natAbs)
    (hmax : ∀ᶠ k in Filter.atTop, x k ^ c ≤ (maxAbs (a k) : ℝ))
    (hrad : ∀ᶠ k in Filter.atTop,
      ((radical (∏ i, a k i) : ℤ) : ℝ) ≤ C * x k ^ d) :
    ENNReal.ofReal (c / d) ≤ quality A := by
  refine le_quality_of_infinite_gt fun r hr ↦ ?_
  have hr_ne : r ≠ ⊤ := (hr.trans ENNReal.ofReal_lt_top).ne
  set q : ℝ := r.toReal
  have hqr : ENNReal.ofReal q = r := ENNReal.ofReal_toReal hr_ne
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hqcd : q < c / d := by
    by_contra hge
    exact hr.not_ge (hqr ▸ ENNReal.ofReal_le_ofReal (not_lt.mp hge))
  set ε : ℝ := c / d - q
  have hε : 0 < ε := sub_pos.mpr hqcd
  have hdε : 0 < d * ε := mul_pos hd hε
  have hdc : d * (q + ε) = c := by
    have hqe : q + ε = c / d := add_sub_cancel q (c / d)
    rw [hqe, mul_div_cancel₀ c hd.ne']
  set M₀ : ℝ := max 2 (Real.exp (q * Real.log C / (d * ε) + 1))
  have hxM : ∀ᶠ k in Filter.atTop, M₀ ≤ x k := Filter.tendsto_atTop.mp hx M₀
  have hall : ∀ᶠ k in Filter.atTop, a k ∈ A ∧ 1 < (∏ i, a k i).natAbs ∧
      x k ^ c ≤ (maxAbs (a k) : ℝ) ∧
      ((radical (∏ i, a k i) : ℤ) : ℝ) ≤ C * x k ^ d ∧
      M₀ ≤ x k :=
    hmem.and (hprod.and (hmax.and (hrad.and hxM)))
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hall
  have hmem_super : ∀ k ≥ K₁, a k ∈ {b ∈ A | r < tupleQuality b} := by
    intro k hk
    obtain ⟨hkA, hkprod, hkmax, hkrad, hkM⟩ := hK₁ k hk
    refine ⟨hkA, ?_⟩
    have hx2 : 2 ≤ x k := (le_max_left _ _).trans hkM
    have hx0 : 0 < x k := by linarith
    have hexp_le : Real.exp (q * Real.log C / (d * ε) + 1) ≤ x k :=
      (le_max_right _ _).trans hkM
    have hlog_x : q * Real.log C / (d * ε) < Real.log (x k) := by
      have hle := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp] at hle
      linarith
    have hqlogC : q * Real.log C < d * ε * Real.log (x k) := by
      linarith [(div_lt_iff₀ hdε).mp hlog_x]
    set R : ℝ := ((radical (∏ i, a k i) : ℤ) : ℝ)
    have hR1 : 1 < R := by
      change (1 : ℝ) < ((radical (∏ i, a k i) : ℤ) : ℝ)
      exact_mod_cast Int.one_lt_radical_iff.mpr hkprod
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
    have hxd_pos : 0 < x k ^ d := Real.rpow_pos_of_pos hx0 d
    have hlogR_le : Real.log R ≤ Real.log C + d * Real.log (x k) := by
      calc Real.log R ≤ Real.log (C * x k ^ d) := Real.log_le_log hR0 hkrad
        _ = Real.log C + Real.log (x k ^ d) := Real.log_mul hC.ne' hxd_pos.ne'
        _ = Real.log C + d * Real.log (x k) := by rw [Real.log_rpow hx0]
    have hxc_pos : 0 < x k ^ c := Real.rpow_pos_of_pos hx0 c
    have hlogM_ge : c * Real.log (x k) ≤ Real.log (maxAbs (a k)) := by
      calc c * Real.log (x k) = Real.log (x k ^ c) := (Real.log_rpow hx0 c).symm
        _ ≤ Real.log (maxAbs (a k)) := Real.log_le_log hxc_pos hkmax
    have hstrict : q * Real.log R < Real.log (maxAbs (a k)) := by
      have h1 : q * Real.log R ≤ q * (Real.log C + d * Real.log (x k)) :=
        mul_le_mul_of_nonneg_left hlogR_le hq0
      have h2 : d * ε * Real.log (x k) + d * q * Real.log (x k) = c * Real.log (x k) := by
        calc d * ε * Real.log (x k) + d * q * Real.log (x k)
            = d * (q + ε) * Real.log (x k) := by ring
          _ = c * Real.log (x k) := by rw [hdc]
      linarith
    have hdiv : q < Real.log (maxAbs (a k)) / Real.log R := (lt_div_iff₀ hlogR_pos).mpr hstrict
    rw [← hqr, tupleQuality_def]
    exact (ENNReal.ofReal_lt_ofReal_iff (hq0.trans_lt hdiv)).mpr hdiv
  intro hfin
  set s : Finset ℕ := (hfin.image maxAbs).toFinset
  set B : ℕ := s.sup id
  set X : ℝ := ((B : ℝ) + 1) ^ c⁻¹
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hx X)
  set k := max K₁ K₂
  have hk1 : K₁ ≤ k := le_max_left K₁ K₂
  have hk2 : K₂ ≤ k := le_max_right K₁ K₂
  have hmem_s : maxAbs (a k) ∈ s :=
    (Set.Finite.mem_toFinset _).mpr ⟨a k, hmem_super k hk1, rfl⟩
  have hmax_le_B : (maxAbs (a k) : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast Finset.le_sup (f := id) hmem_s
  have hB_pos : 0 < (B : ℝ) + 1 := by positivity
  have hX_nonneg : 0 ≤ X := Real.rpow_nonneg hB_pos.le _
  have hXc : (B : ℝ) + 1 ≤ x k ^ c := by
    calc (B : ℝ) + 1 = (((B : ℝ) + 1) ^ c⁻¹) ^ c := by
          rw [← Real.rpow_mul hB_pos.le, inv_mul_cancel₀ hc.ne', Real.rpow_one]
      _ ≤ x k ^ c := Real.rpow_le_rpow hX_nonneg (hK₂ k hk2) hc.le
  have hkmax := (hK₁ k hk1).2.2.1
  linarith

end DiophantineQuality
