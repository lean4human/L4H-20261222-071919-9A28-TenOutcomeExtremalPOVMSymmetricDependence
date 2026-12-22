import Mathlib

open scoped BigOperators Matrix ComplexOrder

abbrev FourMat := Matrix (Fin 4) (Fin 4) ℂ

def tenExponent (i : Fin 4) : ℕ := ![0, 1, 2, 5] i

noncomputable def tenRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 10)

noncomputable def tenVector (a : Fin 10) (i : Fin 4) : ℂ :=
  tenRoot ^ (a.val * tenExponent i) / 2

noncomputable def tenEffect (a : Fin 10) : FourMat :=
  fun i j => (2 / 5 : ℂ) * tenVector a i * star (tenVector a j)

noncomputable def tenSymmetric (a : Fin 10) : FourMat :=
  fun i j => (2 / 5 : ℂ) * tenVector a i * tenVector a j

def tenMeasurement (E : Fin 10 → FourMat) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

def tenExtremal (E : Fin 10 → FourMat) : Prop :=
  ∀ A B : Fin 10 → FourMat, tenMeasurement A → tenMeasurement B →
    (∀ a, A a + B a = (2 : ℂ) • E a) → A = E ∧ B = E

def wishpool_target_prop : Prop :=
  (∀ a, ∑ i, Complex.normSq (tenVector a i) = 1) ∧
  tenMeasurement tenEffect ∧ tenExtremal tenEffect ∧
  ¬ LinearIndependent ℂ tenSymmetric
