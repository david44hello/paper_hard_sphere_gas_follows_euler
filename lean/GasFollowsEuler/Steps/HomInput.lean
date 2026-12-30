-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.Homogeneous

import GasFollowsEuler.Steps.ErrMomentsAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- **Theorems of [R1]** (Hard-sphere Boltzmann gases varying in one direction, doi 10.5281/zenodo.25767900), for solutions that do
not depend on `x` and whose datum has the density one, the mean velocity zero and the temperature one. `bound` is Theorem 2.1
there: the norm of a solution is at most `C (1 + ‖g₀‖_p)` for all times, where `C` depends only on `p` and on a bound for the
relative entropy of the datum. `near` is Proposition 5.7: near the Maxwellian `M` a solution converges to it exponentially
fast. -/
structure CompanionInputs : Prop where
  bound : ∀ p H₀ : ℝ, 6 < p → 0 ≤ H₀ → ∃ C ≥ (1 : ℝ), ∀ (P : ℝ) (g₀ : Vec3 → ℝ) (φ : ℝ → Vec3 → ℝ), 0 ≤ P → VelAdm p P g₀ →
    dens g₀ = 1 → meanV g₀ = 0 → tempV g₀ = 1 → velEnt g₀ stdGas ≤ H₀ → IsHomSolution p φ g₀ →
      ∀ t ≥ 0, weightedSupENNVel p (φ t) ≤ ENNReal.ofReal (C * (1 + P))
  near : ∀ p : ℝ, 6 < p → ∃ lam > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (g₀ : Vec3 → ℝ) (φ : ℝ → Vec3 → ℝ),
    (∃ P : ℝ, VelAdm p P g₀) → dens g₀ = 1 → meanV g₀ = 0 → tempV g₀ = 1 → IsHomSolution p φ g₀ → ∀ d ≤ r₀, 0 ≤ d →
      weightedSupENNVel p (fun v => g₀ v - stdGas v) ≤ ENNReal.ofReal d →
        ∀ t ≥ 0, weightedSupENNVel p (fun v => φ t v - stdGas v) ≤ ENNReal.ofReal (C * Real.exp (-lam * t) * d)

/-- The standard Maxwellian has two-sided Gaussian bounds. -/
private lemma stdGas_gasBd_HomInput : ∃ K ≥ (1 : ℝ), ErrAux.GasBd K stdGas := by
  have hc : (⟨1, 1, 1, 1, 2, fun _ => 0⟩ : RefConst).Good :=
    ⟨by norm_num, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num, fun _ => le_rfl⟩
  obtain ⟨K, hK, hbd⟩ := ErrAux.gas_two_sided hc
  refine ⟨K, hK, ?_⟩
  have hstd := hbd 1 0 1 le_rfl le_rfl (by simp) le_rfl le_rfl
  simpa [stdGas] using hstd

/-- The norm of a datum with the density one, the mean velocity zero and the temperature one bounds its relative entropy. -/
theorem velEnt_le_of_norm {p P : ℝ} (hp : 6 < p) (hP : 1 ≤ P) :
    ∃ H₀ ≥ (0 : ℝ), ∀ g₀ : Vec3 → ℝ, VelAdm p P g₀ → dens g₀ = 1 → meanV g₀ = 0 → tempV g₀ = 1 → velEnt g₀ stdGas ≤ H₀ := by
  obtain ⟨K, hK, hM⟩ := stdGas_gasBd_HomInput
  obtain ⟨C, hC, hbd⟩ := ErrAux.velEnt_bounds hp hK hP
  exact ⟨C, by linarith, fun g₀ hg _ _ _ => (hbd g₀ stdGas hg hM).2.2⟩

/-- So the theorems of [R1] bound the solution in terms of the norm of the datum alone. -/
theorem homogeneousInputs_of_companion (HC : CompanionInputs) : HomogeneousInputs := by
  refine ⟨fun p P hp hP => ?_, HC.near⟩
  obtain ⟨H₀, hH₀, hent⟩ := velEnt_le_of_norm hp hP
  obtain ⟨C, hC, hbd⟩ := HC.bound p H₀ hp hH₀
  refine ⟨C * (1 + P), by nlinarith, fun g₀ φ hg h1 h2 h3 hφ => ?_⟩
  exact hbd P g₀ φ (by linarith) hg h1 h2 h3 (hent g₀ hg h1 h2 h3) hφ

end GasFollowsEuler
