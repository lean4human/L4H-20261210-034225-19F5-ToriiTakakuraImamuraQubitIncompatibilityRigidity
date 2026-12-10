-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Measurement.QubitIncompatibilityRigidity

open D5.S3.Quantum.Measurement
open D5.S3.Quantum.FiniteDimensional (bornProbability)
open D5.S3.Quantum.QuantumChannels.ConcealmentKernelNecessityRefutation (IsPOVM)

private theorem toriiBloch_eq (v : ToriiQubit.BlochVector) :
    ToriiQubit.bloch v = FourQubitParentConstruction.B v :=
  (FourQubitParentConstruction.B_formula v).symm

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, ToriiQubit.Incompatible, ToriiQubit.SCompatible,
    ToriiQubit.IsPOVM, ToriiQubit.marginal, ToriiQubit.effect, ToriiQubit.SignedPermutation,
    QubitIncompatibilityRigidity.claim, QubitIncompatibilityRigidity.Incompatible,
    QubitIncompatibilityRigidity.SCompatible, QubitIncompatibilityRigidity.marginal,
    QubitIncompatibilityRigidity.effect, QubitIncompatibilityRigidity.SignedPermutation,
    IsPOVM, bornProbability, toriiBloch_eq] using QubitIncompatibilityRigidity.result
