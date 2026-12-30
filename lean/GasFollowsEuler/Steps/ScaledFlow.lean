-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.EntropyBalance

public import GasFollowsEuler.Steps.EntropyCrude

public import GasFollowsEuler.Steps.NormBound

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.Restart

public import GasFollowsEuler.Steps.ChangeRef

public import GasFollowsEuler.Steps.Tail

public import GasFollowsEuler.Steps.LinInverse

public import GasFollowsEuler.Steps.FlowRef

public import GasFollowsEuler.Steps.MacroUpper

public import GasFollowsEuler.Steps.GoodTimes

public import GasFollowsEuler.Steps.ScaledFlowAuxCore

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The Maxwellian of the flow in the units of the mean free path, where the time starts at `t₀ = 1/ε`. -/
noncomputable def scaledFlowGas (U : ℝ → ℝ → State) (t₀ t : ℝ) (z : Phase) : ℝ := (U (t / t₀ - 1) (z.1 / t₀)).gas z.2

/-- **Theorem 1.2 in the units of the mean free path**. The datum is given at a time `t₁` in the first half of the time
interval, with constants that do not depend on `t₁`, as the proof of Theorem 1.1 needs it. In the first part the entropy of the
datum is `h' ≤ h`, and the later entropy is at most `C (h' + t₀^{-α})`. The second part bounds the set of times at which the
gas is not near the flow. In the third part the entropy of the datum is small, and then the gas is near the flow at all times
after a bounded time. -/
theorem scaled_flow (H : CitedInputs) {p P h T L₀ : ℝ} {U : ℝ → ℝ → State} (hp : 6 < p) (hP : 1 ≤ P) (hh : 0 ≤ h)
    (hU : IsSmoothFlow T L₀ U) :
    ∃ ts ≥ (1 : ℝ), ∃ W ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∃ α ∈ Ioo (0 : ℝ) 1,
      (∀ t₀ ≥ ts, ∀ t₁ ∈ Icc t₀ ((1 + T / 2) * t₀), ∀ h' ∈ Icc 0 h, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (scaledFlowGas U t₀ t₁) ≤ ENNReal.ofReal h' →
          ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₁ (Icc t₁ ((1 + T) * t₀)) f f₀ ∧
            ∀ t ∈ Icc t₁ ((1 + T) * t₀), phaseNorm p (f t) ≤ ENNReal.ofReal W ∧
              relEnt (f t) (scaledFlowGas U t₀ t) ≤ ENNReal.ofReal (C * (h' + t₀ ^ (-α)))) ∧
      (∀ κ > (0 : ℝ), ∃ C' ≥ (1 : ℝ), ∀ t₀ ≥ ts, ∀ t₁ ∈ Icc t₀ ((1 + T / 2) * t₀), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (scaledFlowGas U t₀ t₁) ≤ ENNReal.ofReal h →
        IsSolution 1 p t₁ (Icc t₁ ((1 + T) * t₀)) f f₀ →
          ∃ Bad : Set ℝ, MeasurableSet Bad ∧ volume Bad ≤ ENNReal.ofReal C' ∧
            ∀ t ∈ Icc t₁ ((1 + T) * t₀), t ∉ Bad →
              phaseNorm p (fun z => f t z - scaledFlowGas U t₀ t z) ≤ ENNReal.ofReal κ) ∧
      ∀ κ > (0 : ℝ), ∃ T₂ ≥ (1 : ℝ), ∃ η > (0 : ℝ), ∃ ts' ≥ ts, ∀ t₀ ≥ ts', ∀ t₁ ∈ Icc t₀ ((1 + T / 2) * t₀),
        ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), phaseNorm p f₀ ≤ ENNReal.ofReal P →
        relEnt f₀ (scaledFlowGas U t₀ t₁) ≤ ENNReal.ofReal η → IsSolution 1 p t₁ (Icc t₁ ((1 + T) * t₀)) f f₀ →
          ∀ t ∈ Icc (t₁ + T₂) ((1 + T) * t₀),
            phaseNorm p (fun z => f t z - scaledFlowGas U t₀ t z) ≤ ENNReal.ofReal κ := by
  have hT := hU.T_pos
  obtain ⟨c, hc, H₁, hH₁, κ₁, hκ₁, T₁, hT₁, W, hW, C, hC, ts, hts, α, hα, hcore⟩ :=
    SFlow.core H hp hP (by linarith : 0 ≤ h + 1) hU
  have hC0 : 0 < C := by linarith
  have hTe : ∀ t₀ ≥ ts, ∀ t₁ ∈ Icc t₀ ((1 + T / 2) * t₀), t₁ ≤ (1 + T) * t₀ := fun t₀ ht₀ t₁ ht₁ =>
    ht₁.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  refine ⟨ts, hts, W, hW, C, hC, α, hα, ?_, ?_, ?_⟩
  · intro t₀ ht₀ t₁ ht₁ h' hh' f₀ hm₀ hpos hn₀ he₀
    obtain ⟨F, A, r, hF⟩ := hcore t₀ ht₀
    obtain ⟨hex, hall⟩ := hF t₁ ht₁ h' ⟨hh'.1, by linarith [hh'.2]⟩ f₀ hn₀ he₀
    obtain ⟨f, hf⟩ := hex hm₀ hpos
    obtain ⟨x₀, y, htr⟩ := hall f hf
    exact ⟨f, hf, fun t ht => ⟨htr.norm t ht, htr.ent t ht⟩⟩
  · intro κ hκ
    obtain ⟨T₂, hT₂, δ₂, hδ₂, t₃, ht₃, hnear⟩ := SFlow.near_of_prod H hc (C := C) hp hH₁ hκ₁ hT₁ hW hκ
    have hT₂0 : 0 < T₂ := by linarith
    have hΦ0 : 0 ≤ C * (h + 1) := by positivity
    have hx1 : 0 ≤ T₂ * (1 + 2 * (C * (h + 1)) / (δ₂ / 4)) := by positivity
    have hx2 : 0 ≤ T * t₃ := by positivity
    refine ⟨1 + T₂ * (1 + 2 * (C * (h + 1)) / (δ₂ / 4)) + T * t₃, by linarith, ?_⟩
    intro t₀ ht₀ t₁ ht₁ f f₀ hn₀ he₀ hf
    have ht0 : 0 < t₀ := by linarith
    rcases le_total t₃ t₀ with h3 | h3
    · obtain ⟨F, A, r, hF⟩ := hcore t₀ ht₀
      obtain ⟨-, hall⟩ := hF t₁ ht₁ h ⟨hh, by linarith⟩ f₀ hn₀ he₀
      obtain ⟨x₀, y, htr⟩ := hall f hf
      obtain ⟨hs, hnear⟩ := hnear t₀ h3
      obtain ⟨k, hk1, hk2⟩ := htr.prod
      have hpow : t₀ ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hts.trans ht₀) (by linarith [hα.1])
      obtain ⟨Bad, hB1, hB2, hB3⟩ := SFlow.exists_bad hT₂0 (by positivity : 0 < δ₂ / 4) hΦ0
        (hk1.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
        (fun t => ¬ totalProd f (t - T₂) t ≤ ENNReal.ofReal δ₂) (by
          intro t ht hPt
          by_contra hlt
          rw [not_le] at hlt
          refine hPt ((hk2 (t - T₂) t (by linarith [ht.1]) (by linarith) ht.2).trans ?_)
          rw [sub_sub_cancel]
          exact SFlow.two_mul_add_le (by positivity) (by positivity) hlt.le (by linarith))
      refine ⟨Bad, hB1, hB2.trans (ENNReal.ofReal_le_ofReal (by linarith)), fun t ht htB => ?_⟩
      obtain ⟨h1, h2⟩ := hB3 t ht htB
      exact hnear α t₁ _ h x₀ U F A r f f₀ y ht₁.1 (hTe t₀ ht₀ t₁ ht₁) hf htr t ⟨h1, ht.2⟩ (not_not.1 h2)
    · refine ⟨Icc t₁ ((1 + T) * t₀), measurableSet_Icc, ?_, fun t ht htB => absurd ht htB⟩
      rw [Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : T * t₀ ≤ T * t₃ := by gcongr
      linarith [ht₁.1]
  · intro κ hκ
    obtain ⟨T₂, hT₂, δ₂, hδ₂, t₃, ht₃, hnear⟩ := SFlow.near_of_prod H hc (C := C) hp hH₁ hκ₁ hT₁ hW hκ
    have hlim : Tendsto (fun t : ℝ => C * t ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα.1).const_mul C
    obtain ⟨t₄, ht₄⟩ := eventually_atTop.1 (hlim.eventually_le_const (by positivity : 0 < δ₂ / 8))
    have hη0 : 0 < min 1 (δ₂ / (8 * C)) := by positivity
    refine ⟨T₂, hT₂, min 1 (δ₂ / (8 * C)), hη0, max ts (max t₃ t₄), le_max_left _ _, ?_⟩
    intro t₀ ht₀ t₁ ht₁ f f₀ hn₀ he₀ hf t ht
    have h1 : ts ≤ t₀ := (le_max_left _ _).trans ht₀
    have h3 : t₃ ≤ t₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ht₀
    have h4 : t₄ ≤ t₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ht₀
    have ht0 : 0 < t₀ := by linarith
    obtain ⟨F, A, r, hF⟩ := hcore t₀ h1
    obtain ⟨-, hall⟩ := hF t₁ ht₁ (min 1 (δ₂ / (8 * C))) ⟨hη0.le, (min_le_left _ _).trans (by linarith)⟩ f₀ hn₀ he₀
    obtain ⟨x₀, y, htr⟩ := hall f hf
    obtain ⟨hs, hnear⟩ := hnear t₀ h3
    obtain ⟨k, hk1, hk2⟩ := htr.prod
    refine hnear α t₁ _ _ x₀ U F A r f f₀ y ht₁.1 (hTe t₀ h1 t₁ ht₁) hf htr t ht ?_
    refine (hk2 (t - T₂) t (by linarith [ht.1]) (by linarith) ht.2).trans ?_
    rw [sub_sub_cancel]
    refine SFlow.two_mul_add_le (by positivity) (by positivity)
      ((lintegral_mono_set (Icc_subset_Icc (by linarith [ht.1]) ht.2)).trans hk1) ?_
    have h5 : C * min 1 (δ₂ / (8 * C)) ≤ δ₂ / 8 := by
      calc _ ≤ C * (δ₂ / (8 * C)) := by gcongr; exact min_le_right _ _
        _ = δ₂ / 8 := by field_simp
    have h6 := ht₄ t₀ h4
    rw [mul_add]
    linarith

end GasFollowsEuler
