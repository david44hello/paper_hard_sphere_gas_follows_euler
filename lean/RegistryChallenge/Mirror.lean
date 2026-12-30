-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Velocity
public import RegistryChallenge.Flows
public import RegistryChallenge.Jump

@[expose] public section
set_option autoImplicit false

/-! A gas above a mirror: reflection, paths, the norm, the entropy and solutions. -/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The reflection `𝖱 v = (-v₁, v₂, v₃)`. -/
noncomputable def mirrorV (v : Vec3) : Vec3 := v - (2 * v 0) • e1

/-- The free path above the mirror at `x = 0`: it starts at `(x, v)` with `x > 0`, and at the wall the velocity `v` becomes
`𝖱 v`. The value after the time `s` is given. -/
noncomputable def mirrorPath (s : ℝ) (z : Phase) : Phase :=
  if 0 ≤ z.1 + s * z.2 0 then (z.1 + s * z.2 0, z.2) else (-(z.1 + s * z.2 0), mirrorV z.2)

/-- The half space `x > 0`. -/
def aboveMirror : Set Phase := {z | 0 < z.1}

/-- `‖·‖_p` for functions on `x > 0`. -/
noncomputable def mirrorNorm (p : ℝ) (g : Phase → ℝ) : ℝ≥0∞ :=
  essSup (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|)) (volume.restrict aboveMirror)

/-- The relative entropy on the half line `x > 0`. -/
noncomputable def mirrorEnt (f g : Phase → ℝ) : ℝ≥0∞ := ∫⁻ z in aboveMirror, ENNReal.ofReal (relDensity (f z) (g z))

/-- A solution above the mirror. The gas fills `x > 0`. Along almost every path that is reflected at the wall the solution is
the integral of its derivative `Q(f, f)`, so that its limits at the wall satisfy `f(t, 0, v) = f(t, 0, 𝖱 v)`. -/
structure IsMirrorSolution (p t₀ : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ≥ t₀, ∀ z, 0 ≤ f t z
  bounded : ∀ T ≥ t₀, ∃ W : ℝ, ∀ t ∈ Icc t₀ T, mirrorNorm p (f t) ≤ ENNReal.ofReal W
  init : f t₀ =ᵐ[volume.restrict aboveMirror] f₀
  mild : ∀ᵐ z : Phase ∂(volume.restrict aboveMirror), ∀ t ≥ t₀,
    IntervalIntegrable (fun s => Q (fun w => f s ((mirrorPath (s - t₀) z).1, w)) (mirrorPath (s - t₀) z).2)
      volume t₀ t ∧
    f t (mirrorPath (t - t₀) z) =
      f t₀ z + ∫ s in t₀..t, Q (fun w => f s ((mirrorPath (s - t₀) z).1, w)) (mirrorPath (s - t₀) z).2

/-- The mirror image of the state `S`. -/
def State.mirror (S : State) : State := ⟨S.ρ, -S.u, S.θ⟩

end GasFollowsEuler
