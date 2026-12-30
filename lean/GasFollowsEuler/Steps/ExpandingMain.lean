-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.ExpandingRef

public import GasFollowsEuler.Steps.Bounded

public import GasFollowsEuler.Steps.WaveMean

public import GasFollowsEuler.Steps.Main

public import GasFollowsEuler.Steps.SmoothFlow

public import GasFollowsEuler.Steps.ExpandingMainAuxE

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- **Theorem 1.3** for data whose entropy relative to the flow is at most `h ε`: the bounds hold for all times, and the gas
converges to the flow. The constants are the same for all data. -/
theorem expanding_flow_survives (H : CitedInputs) {p P h L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State} {U : ℝ → ℝ → State}
    {G : Ref} {X : ℝ → ℝ → ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) (hU : IsExpandingFlow L₀ m B C₀ S U G X) :
    ∃ ε₀ > (0 : ℝ), ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (h * ε) →
        ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) f f₀ ∧
          (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
          (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal C ∧ relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal (C * ε)) ∧
          Tendsto (fun t => phaseNorm p (fun z => f t z - flowGas U t z)) atTop (𝓝 0) := by
  obtain ⟨ts, hts, C, hC, hmain⟩ := XMain.scaled_main H hU hp (le_max_right P 1) hh.le
  refine ⟨ts⁻¹, by positivity, C, ?_⟩
  rintro ε ⟨hε, hεts⟩ f₀ hm₀ hpos hn₀ hE₀
  obtain ⟨t₀, rfl⟩ : ∃ t₀ : ℝ, ε = t₀⁻¹ := ⟨ε⁻¹, (inv_inv ε).symm⟩
  have ht₀0 : 0 < t₀ := inv_pos.1 hε
  have ht₀ : ts ≤ t₀ := (inv_le_inv₀ ht₀0 (by linarith)).1 hεts
  have h0 : ∀ t : ℝ, (1 + t) * t₀ / t₀ - 1 = t := fun t => by field_simp; ring
  -- the datum in the new units
  have hE : relEnt (fun z => f₀ (z.1 / t₀, z.2)) (fun z => (U 0 (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal h := by
    have h1 := XMain.relEnt_scale ht₀0 f₀ (flowGas U 0)
    calc _ = ENNReal.ofReal t₀ * relEnt f₀ (flowGas U 0) := h1
      _ ≤ ENNReal.ofReal t₀ * ENNReal.ofReal (h * t₀⁻¹) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul ht₀0.le]; congr 1; field_simp
  obtain ⟨F, hF, hFb, hFc⟩ := hmain t₀ ht₀ (fun z => f₀ (z.1 / t₀, z.2)) (hm₀.comp (by fun_prop)) (fun z => hpos _)
    (by
      rw [XMain.phaseNorm_scale ht₀0.ne' p f₀]
      exact hn₀.trans (ENNReal.ofReal_le_ofReal (le_max_left P 1))) hE
  -- the solution in the old units
  set f : ℝ → Phase → ℝ := fun t z => F ((1 + t) * t₀) (z.1 * t₀, z.2) with hf
  have hfF : (fun t (z : Phase) => f (t / t₀ - 1) (z.1 / t₀, z.2)) = F := by
    funext t z
    have h1 : (1 + (t / t₀ - 1)) * t₀ = t := by field_simp; ring
    have h2 : z.1 / t₀ * t₀ = z.1 := by field_simp
    simp only [hf, h1, h2]
  have hfF' : ∀ t : ℝ, (fun z : Phase => f t (z.1 / t₀, z.2)) = F ((1 + t) * t₀) := by
    intro t
    have h1 := congrFun hfF ((1 + t) * t₀)
    simpa only [h0] using h1
  have hle : ∀ t : ℝ, 0 ≤ t → t₀ ≤ (1 + t) * t₀ := fun t ht => by nlinarith
  have hsol : ∀ T ≥ (0 : ℝ), IsSolution t₀⁻¹ p 0 (Icc 0 T) f f₀ := by
    intro T hT
    rw [solution_scaling ht₀0 hT, hfF]
    exact XMain.solution_mono Icc_subset_Ici_self hF
  refine ⟨f, XMain.solution_all_times le_rfl hsol, ?_, ?_, ?_⟩
  · intro g hg t ht
    have h1 := (solution_scaling ht₀0 ht).1 (XMain.solution_mono Icc_subset_Ici_self hg)
    have h2 := (solution_scaling ht₀0 ht).1 (hsol t ht)
    have h3 := solution_unique hp (hle t ht) h1 h2 ((1 + t) * t₀) ⟨hle t ht, le_rfl⟩
    simp only [h0] at h3
    exact XMain.ae_unscale (P := fun z => g t z = f t z) ht₀0.ne' h3
  · intro t ht
    obtain ⟨h1, h2⟩ := hFb ((1 + t) * t₀) (hle t ht)
    simp only [h0] at h2
    constructor
    · rw [← XMain.phaseNorm_scale ht₀0.ne' p (f t), hfF']
      exact h1
    · have h3 := XMain.relEnt_scale ht₀0 (f t) (flowGas U t)
      rw [hfF'] at h3
      have h4 : ENNReal.ofReal t₀ * relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal C := h3.symm.trans_le h2
      have h5 : ENNReal.ofReal t₀⁻¹ * ENNReal.ofReal t₀ = 1 := by
        rw [← ENNReal.ofReal_mul hε.le, inv_mul_cancel₀ ht₀0.ne', ENNReal.ofReal_one]
      calc relEnt (f t) (flowGas U t) = ENNReal.ofReal t₀⁻¹ * (ENNReal.ofReal t₀ * relEnt (f t) (flowGas U t)) := by
            rw [← mul_assoc, h5, one_mul]
        _ ≤ ENNReal.ofReal t₀⁻¹ * ENNReal.ofReal C := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul hε.le, mul_comm]
  · have h1 : Tendsto (fun t : ℝ => (1 + t) * t₀) atTop atTop :=
      (tendsto_atTop_add_const_left _ 1 tendsto_id).atTop_mul_const ht₀0
    refine (hFc.comp h1).congr fun t => ?_
    simp only [Function.comp, h0]
    rw [← XMain.phaseNorm_scale ht₀0.ne' p (fun z => f t z - flowGas U t z)]
    have h2 := hfF' t
    congr 1
    funext z
    rw [← congrFun h2 z]
    rfl

end GasFollowsEuler
