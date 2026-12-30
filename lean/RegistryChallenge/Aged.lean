-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Velocity
public import RegistryChallenge.Flows
public import RegistryChallenge.Jump
public import RegistryChallenge.Mirror

@[expose] public section
set_option autoImplicit false

/-! The rarefaction wave of the age t, for t = 0 the jump, and solutions above a mirror with the mean free path. -/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `M^R(x / t, v)` for `t ≠ 0`, and for `t = 0` the jump from `M₋` to `M₊` at `x = 0`: the rarefaction wave of the age `t` in
Theorems 1.10 and 1.11. -/
noncomputable def agedGas (L R : State) (t : ℝ) (z : Phase) : ℝ := if t = 0 then jumpGas L R z else waveGas L R t z

/-- A solution of `∂_t f + v₁ ∂_x f = ε⁻¹ Q(f, f)` above the mirror. For `ε = 1` this is `IsMirrorSolution`. -/
structure IsMirrorSolutionEps (ε p t₀ : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ≥ t₀, ∀ z, 0 ≤ f t z
  bounded : ∀ T ≥ t₀, ∃ W : ℝ, ∀ t ∈ Icc t₀ T, mirrorNorm p (f t) ≤ ENNReal.ofReal W
  init : f t₀ =ᵐ[volume.restrict aboveMirror] f₀
  mild : ∀ᵐ z : Phase ∂(volume.restrict aboveMirror), ∀ t ≥ t₀,
    IntervalIntegrable (fun s => Q (fun w => f s ((mirrorPath (s - t₀) z).1, w)) (mirrorPath (s - t₀) z).2)
      volume t₀ t ∧
    f t (mirrorPath (t - t₀) z) =
      f t₀ z + ε⁻¹ * ∫ s in t₀..t, Q (fun w => f s ((mirrorPath (s - t₀) z).1, w)) (mirrorPath (s - t₀) z).2

end GasFollowsEuler
