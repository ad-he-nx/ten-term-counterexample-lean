module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.Coprime.Basic

/-!
# The proper subsum condition

Selected declarations from Google DeepMind's PaperLib, licensed under Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/PaperLib/NumberTheory/UnitEquation/NConjecture/Subsum.lean

This excerpt retains the subsum condition and two consequences, with Mathlib imports only.
The retained definitions and proofs are unchanged. See THIRD-PARTY-NOTICES.txt.
-/

public section

namespace DiophantineQuality

/-- An integer $n$-tuple `a : Fin n → ℤ` satisfies the *subsum condition* (`SSC`) if no nonempty
proper subset `b` of indices (meaning both `b` and `bᶜ` are nonempty) has vanishing coordinate sum
`∑ i ∈ b, a i = 0`. -/
def SSC {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ b : Finset (Fin n), b.Nonempty → bᶜ.Nonempty → ∑ i ∈ b, a i ≠ 0

/-- Definitional unfolding of `DiophantineQuality.SSC`. -/
theorem ssc_def {n : ℕ} (a : Fin n → ℤ) :
    SSC a ↔ ∀ b : Finset (Fin n), b.Nonempty → bᶜ.Nonempty → ∑ i ∈ b, a i ≠ 0 :=
  Iff.rfl

/-- An integer $n$-tuple `a` satisfies the subsum condition if and only if every index subset whose
coordinates sum to zero is either empty or the full index set `Finset.univ`. -/
theorem ssc_iff_eq_empty_or_eq_univ {n : ℕ} {a : Fin n → ℤ} :
    SSC a ↔ ∀ b : Finset (Fin n), ∑ i ∈ b, a i = 0 → b = ∅ ∨ b = Finset.univ := by
  rw [ssc_def]
  refine ⟨fun h b hsum ↦ ?_, fun h b hb hbc hsum ↦ ?_⟩
  · by_cases hb : b = ∅
    · exact Or.inl hb
    · refine Or.inr ?_
      by_contra hbu
      have hne : b.Nonempty := Finset.nonempty_iff_ne_empty.mpr hb
      have hcne : bᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simp [hbu])
      exact h b hne hcne hsum
  · rcases h b hsum with rfl | rfl
    · exact hb.ne_empty rfl
    · simp at hbc

/-- Every coordinate of an integer $n$-tuple with $n \ge 2$ satisfying the subsum condition is
nonzero. -/
theorem SSC.entry_ne_zero {n : ℕ} {a : Fin n → ℤ} (h : SSC a) (hn : 2 ≤ n) (i : Fin n) :
    a i ≠ 0 := by
  have hcne : ({i}ᶜ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  simpa using h {i} (Finset.singleton_nonempty i) hcne

end DiophantineQuality
