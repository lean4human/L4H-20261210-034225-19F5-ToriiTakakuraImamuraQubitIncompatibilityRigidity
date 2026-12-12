-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Measurement.QubitIncompatibilityRigidity

open D5.S3.Quantum.Measurement
open D5.S3.Quantum.FiniteDimensional
open D5.S3.Quantum.Foundation

private theorem toriiBloch_eq (v : ToriiQubit.BlochVector) :
    ToriiQubit.bloch v = FourQubitParentConstruction.B v :=
  (FourQubitParentConstruction.B_formula v).symm

private theorem upstreamEffect_eq (v : ToriiQubit.BlochVector) (s : Fin 2) :
    QubitIncompatibilityRigidity.effect v s = ToriiQubit.effect v s := by
  simp only [QubitIncompatibilityRigidity.effect, ToriiQubit.effect, toriiBloch_eq]

private theorem upstreamMarginal_eq (G : Fin 2 × Fin 2 → ToriiQubit.Matrix₂) (i s : Fin 2) :
    QubitIncompatibilityRigidity.marginal G i s = ToriiQubit.marginal G i s := rfl

private theorem bornProbability_eq_trace (ρ E : ToriiQubit.Matrix₂) :
    bornProbability ρ E = Matrix.trace (ρ * E) := by
  unfold bornProbability
  first
  | rfl
  | rw [Matrix.trace_mul_comm]

private def toriiDensityEquiv :
    ToriiQubit.DensityState ≃ FiniteStateChannel.DensityState (Fin 2) where
  toFun ρ := ⟨ρ.1, ρ.2.1, ρ.2.2⟩
  invFun := by
    rintro ⟨ρ, hpos, htrace⟩
    exact ⟨ρ, hpos, htrace⟩
  left_inv := by
    rintro ⟨ρ, hpos, htrace⟩
    rfl
  right_inv := by
    rintro ⟨ρ, hpos, htrace⟩
    rfl

private theorem toriiSCompatible_iff (a : Fin 2 → ToriiQubit.BlochVector)
    {S : Set ToriiQubit.DensityState} {T : Set (FiniteStateChannel.DensityState (Fin 2))}
    (hST : ∀ ρ, ρ ∈ S ↔ toriiDensityEquiv ρ ∈ T) :
    ToriiQubit.SCompatible S a ↔ QubitIncompatibilityRigidity.SCompatible T a := by
  unfold ToriiQubit.SCompatible QubitIncompatibilityRigidity.SCompatible
  constructor
  · rintro ⟨G, hG, hm⟩
    refine ⟨G, ?_, ?_⟩
    · exact hG
    · intro ρ hρ i s
      obtain ⟨σ, rfl⟩ := toriiDensityEquiv.surjective ρ
      simp only [bornProbability_eq_trace, upstreamEffect_eq, upstreamMarginal_eq]
      exact hm σ ((hST σ).mpr hρ) i s
  · rintro ⟨G, hG, hm⟩
    refine ⟨G, ?_, ?_⟩
    · exact hG
    · intro ρ hρ i s
      have h := hm (toriiDensityEquiv ρ) ((hST ρ).mp hρ) i s
      simp only [bornProbability_eq_trace, upstreamEffect_eq, upstreamMarginal_eq] at h
      exact h

private theorem toriiIncompatible_iff (a : Fin 2 → ToriiQubit.BlochVector) :
    ToriiQubit.Incompatible a ↔ QubitIncompatibilityRigidity.Incompatible a := by
  unfold ToriiQubit.Incompatible QubitIncompatibilityRigidity.Incompatible
  exact not_congr (toriiSCompatible_iff a (S := Set.univ) (T := Set.univ)
    (fun _ => ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩))

theorem wishpool_solution : wishpool_target_prop := by
  intro a b ha hb hia hib
  have hcompat :
      (∀ S : Set ToriiQubit.DensityState,
        ToriiQubit.SCompatible S a ↔ ToriiQubit.SCompatible S b) ↔
      (∀ T : Set (FiniteStateChannel.DensityState (Fin 2)),
        QubitIncompatibilityRigidity.SCompatible T a ↔
          QubitIncompatibilityRigidity.SCompatible T b) := by
    constructor
    · intro h T
      let S : Set ToriiQubit.DensityState := Set.preimage toriiDensityEquiv T
      have hST (ρ : ToriiQubit.DensityState) : ρ ∈ S ↔ toriiDensityEquiv ρ ∈ T := Iff.rfl
      exact (toriiSCompatible_iff a hST).symm.trans ((h S).trans (toriiSCompatible_iff b hST))
    · intro h S
      let T : Set (FiniteStateChannel.DensityState (Fin 2)) :=
        Set.preimage toriiDensityEquiv.symm S
      have hST (ρ : ToriiQubit.DensityState) : ρ ∈ S ↔ toriiDensityEquiv ρ ∈ T := by
        change ρ ∈ S ↔ toriiDensityEquiv.symm (toriiDensityEquiv ρ) ∈ S
        rw [Equiv.symm_apply_apply]
      exact (toriiSCompatible_iff a hST).trans ((h T).trans (toriiSCompatible_iff b hST).symm)
  have hrigidity := QubitIncompatibilityRigidity.result a b ha hb
    ((toriiIncompatible_iff a).mp hia) ((toriiIncompatible_iff b).mp hib)
  exact hcompat.trans hrigidity
