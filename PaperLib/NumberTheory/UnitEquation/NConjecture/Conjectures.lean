module

public import PaperLib.NumberTheory.UnitEquation.NConjecture.Quality
public import PaperLib.NumberTheory.UnitEquation.NConjecture.Subsum
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# The Browkin–Brzeziński conjecture

Selected declarations from Google DeepMind's PaperLib, licensed under Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/PaperLib/NumberTheory/UnitEquation/NConjecture/Conjectures.lean

This excerpt retains the admissible set and conjecture, with their defining equivalences.
The retained definitions and proofs are unchanged. See THIRD-PARTY-NOTICES.txt.
-/

public section

namespace DiophantineQuality

/-- Browkin and Brzeziński's admissible set $A(n) \subseteq \mathbb{Z}^n$ of integer $n$-tuples
with vanishing total sum, satisfying the subsum condition `SSC`, and having global greatest common
divisor `Finset.univ.gcd a = 1`. -/
def nConjectureTuples (n : ℕ) : Set (Fin n → ℤ) :=
  {a | ∑ i, a i = 0 ∧ SSC a ∧ Finset.univ.gcd a = 1}

/-- Membership characterization for `DiophantineQuality.nConjectureTuples`. -/
@[simp, grind =]
theorem mem_nConjectureTuples_iff {n : ℕ} {a : Fin n → ℤ} :
    a ∈ nConjectureTuples n ↔ ∑ i, a i = 0 ∧ SSC a ∧ Finset.univ.gcd a = 1 :=
  Iff.rfl

/-- Definitional expansion of `DiophantineQuality.nConjectureTuples`. -/
theorem nConjectureTuples_def (n : ℕ) :
    nConjectureTuples n = {a | ∑ i, a i = 0 ∧ SSC a ∧ Finset.univ.gcd a = 1} := by
  rfl

/-- **Browkin and Brzeziński's $n$-conjecture** (J. Browkin and J. Brzeziński, *Some remarks on the
$abc$-conjecture*, Math. Comp. 62 (1994), no. 206, 931–939): for arity $n$ (formulated in the
literature for $n \ge 3$), the set quality of $A(n)$ equals $2n - 5$. -/
def NConjecture (n : ℕ) : Prop :=
  quality (nConjectureTuples n) = (2 * n - 5 : ℕ)

/-- Definitional unfolding of `DiophantineQuality.NConjecture`. -/
theorem nConjecture_def (n : ℕ) :
    NConjecture n ↔ quality (nConjectureTuples n) = (2 * n - 5 : ℕ) :=
  Iff.rfl

end DiophantineQuality
