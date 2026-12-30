-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas

@[expose] public section
set_option autoImplicit false

/-! The mean velocity in the direction of the x-axis, and the distance of two states. -/

namespace GasFollowsEuler

open MeasureTheory Set BoltzmannRelaxation

open scoped ENNReal

/-- The mean velocity `u = ρ⁻¹ ∫ v₁ g dv` in the direction of the `x`-axis. -/
noncomputable def velU (g : Vec3 → ℝ) : ℝ := massFlux g / dens g

/-- The distance of two states: the sum of the distances of the densities, the velocities and the temperatures. -/
noncomputable def stateDist (S S' : State) : ℝ := |S.ρ - S'.ρ| + |S.u - S'.u| + |S.θ - S'.θ|

end GasFollowsEuler
