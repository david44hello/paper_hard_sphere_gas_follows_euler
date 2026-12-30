-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomInput

public import GasFollowsEuler.Steps.Uniqueness

import GasFollowsEuler.Steps.HomNearAuxD

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The moments of a datum with density one, mean velocity zero and temperature one. -/
private lemma zm_of_state {p P : ℝ} (hp : 6 < p) {g₀ g : Vec3 → ℝ} (hg : VelAdm p P g₀) (h1 : dens g₀ = 1)
    (h2 : meanV g₀ = 0) (h3 : tempV g₀ = 1) (he : g =ᵐ[volume] g₀) : HomNear.ZM fun v => g v - stdGas v := by
  have hb : ∀ᵐ v : Vec3, ang v ^ p * |g₀ v| ≤ max P 0 :=
    (HomNear.hom_velNorm_iff (le_max_right _ _) g₀).mp
      (hg.bound.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hi := HomNear.int_moments (by linarith) hg.meas hb
  have m0 : ∫ v, g₀ v = 1 := h1
  have m1 : ∫ v, g₀ v • v = 0 := by
    unfold meanV at h2
    rwa [h1, inv_one, one_smul] at h2
  have m2 : ∫ v, ‖v‖ ^ 2 * g₀ v = 3 := by
    unfold tempV at h3
    rw [h1, h2] at h3
    simp only [sub_zero, mul_one] at h3
    linarith
  have hz := (HomNear.zm_iff hi).mpr ⟨m0, m1, m2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hz.1]; refine integral_congr_ae ?_
    filter_upwards [he] with v hv; rw [hv]
  · rw [← hz.2.1]; refine integral_congr_ae ?_
    filter_upwards [he] with v hv; rw [hv]
  · rw [← hz.2.2]; refine integral_congr_ae ?_
    filter_upwards [he] with v hv; rw [hv]

/-- The stability of [R1, Proposition 5.7] for homogeneous solutions: near the Maxwellian a solution converges to it exponentially
fast. -/
theorem homogeneous_stability (H : CitedInputs) :
    ∀ p : ℝ, 6 < p → ∃ lam > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (g₀ : Vec3 → ℝ) (φ : ℝ → Vec3 → ℝ),
      (∃ P : ℝ, VelAdm p P g₀) → dens g₀ = 1 → meanV g₀ = 0 → tempV g₀ = 1 → IsHomSolution p φ g₀ → ∀ d ≤ r₀, 0 ≤ d →
        weightedSupENNVel p (fun v => g₀ v - stdGas v) ≤ ENNReal.ofReal d →
          ∀ t ≥ 0, weightedSupENNVel p (fun v => φ t v - stdGas v) ≤ ENNReal.ofReal (C * Real.exp (-lam * t) * d) := by
  intro p hp
  obtain ⟨lam, hlam, r, hr, C, hC, hmain⟩ := HomNear.vel_near H hp
  refine ⟨lam, hlam, r, hr, C, hC, ?_⟩
  intro g₀ φ ⟨P, hP⟩ h1 h2 h3 hφ d hdr hd0 hd t ht
  have hv := Profile.velSol_of_isHomSolution hφ
  have hz := zm_of_state hp hP h1 h2 h3 hv.init
  have hC0 : 0 ≤ C := by linarith
  have h0 : ∀ᵐ v : Vec3, ang v ^ p * |φ 0 v - stdGas v| ≤ d := by
    filter_upwards [(HomNear.hom_velNorm_iff hd0 _).mp hd, hv.init] with v h4 h5
    rw [h5]; exact h4
  refine (HomNear.hom_velNorm_iff (by positivity) _).mpr ?_
  rcases hd0.eq_or_lt with h4 | h4
  · -- the datum is the Maxwellian
    have hn : ∀ n : ℕ, ∀ᵐ v : Vec3, ang v ^ p * |φ t v - stdGas v| ≤ C * Real.exp (-lam * t) * (r * (1 / ((n : ℝ) + 1))) := by
      intro n
      have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      refine hmain φ g₀ hv hz _ ⟨by positivity, mul_le_of_le_one_right hr.le hn1⟩ (h0.mono fun v h5 => ?_) t ht
      refine h5.trans ?_
      rw [← h4]; positivity
    filter_upwards [ae_all_iff.mpr hn] with v h5
    have hlim : Tendsto (fun n : ℕ => C * Real.exp (-lam * t) * (r * (1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (C * Real.exp (-lam * t) * (r * 0))) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r).const_mul _
    have h6 := ge_of_tendsto' hlim h5
    rw [← h4]; simpa using h6
  · exact hmain φ g₀ hv hz d ⟨h4, hdr⟩ h0 t ht

end GasFollowsEuler
