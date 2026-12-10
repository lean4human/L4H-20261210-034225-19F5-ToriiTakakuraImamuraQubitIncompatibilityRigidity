import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder CStarAlgebra

abbrev ToriiQubit.Matrix₂ := Matrix (Fin 2) (Fin 2) ℂ
abbrev ToriiQubit.BlochVector := EuclideanSpace ℝ (Fin 3)

/-- Qubit density matrices are positive and have trace one. -/
def ToriiQubit.DensityState :=
  {ρ : CStarMatrix (Fin 2) (Fin 2) ℂ // 0 ≤ ρ ∧ Matrix.trace ρ = 1}

/-- The Pauli matrix combination with real coefficients `v`. -/
noncomputable def ToriiQubit.bloch (v : ToriiQubit.BlochVector) : ToriiQubit.Matrix₂ :=
  !![(v 2 : ℂ), (v 0 : ℂ) - Complex.I * (v 1 : ℂ);
    (v 0 : ℂ) + Complex.I * (v 1 : ℂ), -(v 2 : ℂ)]

/-- The effects in Eq. (3), with indices 0 and 1 denoting the two signs. -/
noncomputable def ToriiQubit.effect (v : ToriiQubit.BlochVector) (s : Fin 2) :
    ToriiQubit.Matrix₂ :=
  (1 / 2 : ℂ) • ((1 : ToriiQubit.Matrix₂) +
    (if s = 0 then (1 : ℂ) else -1) • ToriiQubit.bloch v)

def ToriiQubit.IsPOVM (G : Fin 2 × Fin 2 → ToriiQubit.Matrix₂) : Prop :=
  (∀ x, (G x).PosSemidef) ∧ ∑ x, G x = 1

noncomputable def ToriiQubit.marginal (G : Fin 2 × Fin 2 → ToriiQubit.Matrix₂)
    (i s : Fin 2) : ToriiQubit.Matrix₂ :=
  if i = 0 then ∑ t : Fin 2, G (s, t) else ∑ t : Fin 2, G (t, s)

/-- Definition 2 for a pair of binary qubit observables. -/
def ToriiQubit.SCompatible (S : Set ToriiQubit.DensityState)
    (a : Fin 2 → ToriiQubit.BlochVector) : Prop :=
  ∃ G : Fin 2 × Fin 2 → ToriiQubit.Matrix₂, ToriiQubit.IsPOVM G ∧
    ∀ ρ ∈ S, ∀ i s : Fin 2,
      Matrix.trace (CStarMatrix.ofMatrix.symm ρ.1 * ToriiQubit.marginal G i s) =
        Matrix.trace (CStarMatrix.ofMatrix.symm ρ.1 * ToriiQubit.effect (a i) s)

def ToriiQubit.Incompatible (a : Fin 2 → ToriiQubit.BlochVector) : Prop :=
  ¬ ToriiQubit.SCompatible (Set.univ : Set ToriiQubit.DensityState) a

def ToriiQubit.SignedPermutation (a b : Fin 2 → ToriiQubit.BlochVector) : Prop :=
  ∃ (π : Equiv.Perm (Fin 2)) (ε : Fin 2 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, b i = ε i • a (π i)

/-- Operational equivalence for two incompatible pairs with arbitrary Bloch lengths. -/
def wishpool_target_prop : Prop :=
  ∀ a b : Fin 2 → ToriiQubit.BlochVector,
    (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
    ToriiQubit.Incompatible a → ToriiQubit.Incompatible b →
    ((∀ S : Set ToriiQubit.DensityState, ToriiQubit.SCompatible S a ↔
        ToriiQubit.SCompatible S b) ↔ ToriiQubit.SignedPermutation a b)
