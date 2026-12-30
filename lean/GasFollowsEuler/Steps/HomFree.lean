-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomInput

public import BoltzmannRelaxation.Proofs.PartA_Main

public import GasFollowsEuler.Steps.HomFreeAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The uniform bound of [R1, Theorem 2.1] for homogeneous solutions. For them there is a short proof that uses the conservation
laws and the bound for the entropy at one time only: the collision frequency is bounded from below, and at bounded velocities a
large gain needs a large entropy. So a bound `S` for the norm improves to `(1 - η) S + B`. -/
theorem homogeneous_bound_free (H : CitedInputs) :
    ∀ p H₀ : ℝ, 6 < p → 0 ≤ H₀ → ∃ C ≥ (1 : ℝ), ∀ (P : ℝ) (g₀ : Vec3 → ℝ) (φ : ℝ → Vec3 → ℝ), 0 ≤ P → VelAdm p P g₀ →
      dens g₀ = 1 → meanV g₀ = 0 → tempV g₀ = 1 → velEnt g₀ stdGas ≤ H₀ → IsHomSolution p φ g₀ →
        ∀ t ≥ 0, weightedSupENNVel p (φ t) ≤ ENNReal.ofReal (C * (1 + P)) := by
  exact fun p H₀ hp hH₀ => HomFreeAux.bound H hp hH₀

end GasFollowsEuler
