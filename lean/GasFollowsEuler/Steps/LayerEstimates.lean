-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.LinStability

public import GasFollowsEuler.Steps.Homogeneous

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.Restart

public import GasFollowsEuler.Steps.LayerEstimatesAux14

public import GasFollowsEuler.Steps.LayerEstimatesAux17

public import GasFollowsEuler.Steps.LayerEstimatesAux19

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- From a bound for each `ε` to one function that tends to zero. -/
private lemma pick_delta {G : ℝ → ℝ → Prop} (hmono : ∀ t e e', G t e → e ≤ e' → G t e')
    (h : ∀ ε > (0 : ℝ), ∃ ts ≥ (2 : ℝ), ∀ t ≥ ts, G t ε) :
    ∃ ts ≥ (2 : ℝ), ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ t ≥ ts, 0 ≤ δ t ∧ G t (δ t) := by
  obtain ⟨ts, hts, h1⟩ := h 1 one_pos
  set I : ℝ → Set ℝ := fun t => {e | 0 < e ∧ G t e} with hI
  have hbd : ∀ t, BddBelow (I t) := fun t => ⟨0, fun e he => he.1.le⟩
  have h0 : ∀ t, 0 ≤ sInf (I t) := fun t => Real.sInf_nonneg fun e he => he.1.le
  refine ⟨ts, hts, fun t => sInf (I t) + 1 / t, ?_, fun t ht => ?_⟩
  · have h2 : Tendsto (fun t => sInf (I t)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨t', _, h3⟩ := h (ε / 2) (by positivity)
      refine ⟨t', fun t ht => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 t)]
      have : sInf (I t) ≤ ε / 2 := csInf_le (hbd t) ⟨by positivity, h3 t ht⟩
      linarith
    have h3 : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    simpa using h2.add h3
  · have ht0 : 0 < t := by linarith
    have ht1 : 0 < 1 / t := by positivity
    refine ⟨by have := h0 t; positivity, ?_⟩
    obtain ⟨e, he, hlt⟩ := exists_lt_of_csInf_lt (⟨1, one_pos, h1 t ht⟩ : (I t).Nonempty) (lt_add_of_pos_right (sInf (I t)) ht1)
    exact hmono t e _ he.2 hlt.le

open LayerAux in
/-- The initial layer, for each bound of the distance to the homogeneous solutions. -/
lemma layer_eps (H : CitedInputs) (HR : HomogeneousInputs) {p L₀ : ℝ} (hp : 6 < p) {F : ℝ → Vec3 → ℝ}
    (hF : IsFarDatum p L₀ F) {φ : ℝ → ℝ → Vec3 → ℝ}
    (hφ : ∀ x, IsHomSolution p (fun τ => φ τ x) (F x)) :
    ∃ Λ ≥ (1 : ℝ), ∃ α ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ ts ≥ (2 : ℝ), ∀ t₀ ≥ ts, ∃ f : ℝ → Phase → ℝ,
      IsSolution 1 p 0 (Icc 0 (Λ * Real.log t₀)) f (fun z => F (z.1 / t₀) z.2) ∧
        (∀ t ∈ Icc 0 (Λ * Real.log t₀), PB p C (f t) ∧ (PhiM φ → PB p ε (fun z => f t z - φ t (z.1 / t₀) z.2))) ∧
        PB p (C * t₀ ^ (-α)) (fun z => f (Λ * Real.log t₀) z - (gasState (F (z.1 / t₀))).gas z.2) ∧
        relEnt (f (Λ * Real.log t₀)) (fun z => (gasState (F (z.1 / t₀))).gas z.2) ≤ ENNReal.ofReal (C * t₀ ^ (-α)) := by
  obtain ⟨m, B, hm, hm1, hB, hbox⟩ := far_box hp hF
  have hβ := bet_pos (by linarith : 0 < B)
  set κ : ℝ := min (1 / 16) (bet B * m / 4) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ 1 / 16 := min_le_left _ _
  have hκ2 : 4 * κ ≤ bet B * m := by have : κ ≤ bet B * m / 4 := min_le_right _ _; linarith
  obtain ⟨γ, hγ, K, hK, ε₂, hε₂, hgau⟩ := gauss_tail H hp hm hB
  obtain ⟨Λ, hΛ, hΛγ, C, hC, hlay⟩ := layer1 H HR hp hF hφ (4 / γ) hκ0 (by linarith)
  obtain ⟨ℓ, hℓ, C₅, hC₅, hfar⟩ := far_away H hp hF hC
  obtain ⟨CL, hCL, hlip⟩ := far_lip hp hF hm hm1 hB hbox
  have hL1 : (1 : ℝ) ≤ max L₀ 1 := le_max_right _ _
  obtain ⟨Cf, hCf, te, hte, hent⟩ := ent_layer (K := K) (κ := κ) (L := max L₀ 1) (c₅ := C₅ * Λ) (C₅ := C₅) (ℓ := ℓ) (W := C)
    hp hm hB hC (by linarith) hκ0 hκ1 hκ2 hL1 (by linarith) hℓ
  have hΛ0 : 0 < Λ := by linarith
  have hγΛ : 4 ≤ γ * Λ := by rw [div_le_iff₀ hγ] at hΛγ; linarith
  refine ⟨Λ, hΛ, κ, ⟨hκ0, by linarith⟩, max C Cf, hC.trans (le_max_left _ _), ?_⟩
  intro ε hε
  obtain ⟨ts, hts, h1⟩ := hlay ε hε
  -- the smallness for the Gaussian tail
  have hev1 : ∀ᶠ t₀ : ℝ in atTop, t₀ ^ (-(1 - κ)) ≤ ε₂ :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - κ)).eventually (gt_mem_nhds hε₂)).mono fun x hx => hx.le
  have hev2 : ∀ᶠ t₀ : ℝ in atTop, t₀ ^ (-κ) ≤ 1 / CL :=
    ((tendsto_rpow_neg_atTop hκ0).eventually (gt_mem_nhds (by positivity : 0 < 1 / CL))).mono fun x hx => hx.le
  obtain ⟨t', ht'⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨max ts (max te t'), hts.trans (le_max_left _ _), ?_⟩
  intro t₀ ht₀
  have hx1 : ts ≤ t₀ := (le_max_left _ _).trans ht₀
  have hx2 : te ≤ t₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ht₀)
  obtain ⟨y1, y2⟩ := ht' t₀ ((le_max_right _ _).trans ((le_max_right _ _).trans ht₀))
  have ht2 : 2 ≤ t₀ := hts.trans hx1
  have ht0 : 0 < t₀ := by linarith
  have ht1 : 1 ≤ t₀ := by linarith
  set lg := Real.log t₀ with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg ht1
  set t1 : ℝ := Λ * lg with ht1d
  have ht10 : 0 ≤ t1 := by positivity
  have hexplg : ∀ c : ℝ, Real.exp (c * lg) = t₀ ^ c := fun c => by rw [Real.rpow_def_of_pos ht0, mul_comm]
  obtain ⟨f, hf, hfb, hfφ, hfM⟩ := h1 t₀ hx1
  have hend : t1 ∈ Icc 0 t1 := right_mem_Icc.mpr ht10
  have hhalf : 0 ≤ t1 / 2 := by positivity
  have hend2 : t1 ∈ Icc (t1 / 2) t1 := ⟨by linarith, le_rfl⟩
  have hε' : t₀ ^ (-1 + κ) = t₀ ^ (-(1 - κ)) := by congr 1; ring
  have hpw : 0 < t₀ ^ (-1 + κ) := Real.rpow_pos_of_pos ht0 _
  have hSb : ∀ x, (gasState (F (x / t₀))).InBox m B := fun x => far_inbox hF (hbox _)
  have hSm : Measurable fun z : Phase => (gasState (F (z.1 / t₀))).gas z.2 := by
    have e : (fun z : Phase => (gasState (F (z.1 / t₀))).gas z.2) = LMz (scF F t₀) := by ext z; rw [far_state hF]; rfl
    rw [e]; exact LMz_meas (scF_meas hF.meas t₀)
  -- the Gaussian tail
  have htail := hgau (t1 / 2) t1 f (f (t1 / 2)) (fun x => gasState (F (x / t₀))) (CL / t₀) (t₀ ^ (-1 + κ))
    (solution_restart hp hhalf (by linarith) hf) hSb hSm (fun x y v => by
      refine (hlip (x / t₀) (y / t₀) v).trans (le_of_eq ?_)
      rw [← sub_div, abs_div, abs_of_pos ht0]; unfold Gw; ring) (by positivity) (by
      have e1 : t₀ ^ (-1 + κ) = t₀⁻¹ * (t₀ ^ (-κ))⁻¹ := by
        rw [Real.rpow_add ht0, Real.rpow_neg_one, Real.rpow_neg ht0.le, inv_inv]
      have e2 : CL ≤ (t₀ ^ (-κ))⁻¹ := by
        rw [le_inv_comm₀ (by linarith) (Real.rpow_pos_of_pos ht0 _), ← one_div]; exact y2
      rw [e1, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left e2 (by positivity)) (by rw [hε']; exact y1) hfM t1 hend2
  have hdec : Real.exp (-γ * (t1 - t1 / 2)) ≤ t₀ ^ (-2 : ℝ) := by
    rw [← hexplg]
    refine Real.exp_le_exp.mpr ?_
    have : 4 * lg ≤ γ * Λ * lg := mul_le_mul_of_nonneg_right hγΛ hlg0
    rw [ht1d]; linarith
  have hent' := hent t₀ hx2 (fun x => gasState (F (x / t₀))) (f t1) hSb (hf.nonneg t1 hend) (hfb t1 hend) (hfM t1 hend2) (by
      filter_upwards [htail] with z hz
      refine hz.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := mul_le_mul_of_nonneg_right hdec (tp_pos p z.2).le
      linarith) (by
      filter_upwards [hfar t₀ ht1 t1 ht10 f hf hfb] with z hz hz2
      refine (hz hz2).trans (le_of_eq ?_)
      have : Real.exp (C₅ * t1) = t₀ ^ (C₅ * Λ) := by rw [← hexplg, ht1d]; congr 1; ring
      rw [this])
  have hpκ : 0 < t₀ ^ (-κ) := Real.rpow_pos_of_pos ht0 _
  refine ⟨f, hf, fun t ht => ⟨(hfb t ht).mono (le_max_left _ _), fun h => hfφ h t ht⟩, (hfM t1 hend2).mono ?_, hent'.trans ?_⟩
  · have h3 : t₀ ^ (-1 + κ) ≤ t₀ ^ (-κ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    exact h3.trans (le_mul_of_one_le_left hpκ.le (hC.trans (le_max_left _ _)))
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hpκ.le)

/-- **The initial layer** (Steps 1 to 6 in Section 5.6), in the units of the mean free path with `t₀ = 1/ε`, where the time begins at
zero. Up to the time `t₁ = Λ log t₀` the gas follows at each point the homogeneous solution, at this time it is close to the
Maxwellian with the density, the velocity and the temperature of the datum, and the entropy relative to it is small. -/
theorem layer_estimates (H : CitedInputs) (HR : HomogeneousInputs) {p L₀ : ℝ} (hp : 6 < p) {F : ℝ → Vec3 → ℝ}
    (hF : IsFarDatum p L₀ F) {φ : ℝ → ℝ → Vec3 → ℝ} (hφm : Measurable fun q : (ℝ × ℝ) × Vec3 => φ q.1.1 q.1.2 q.2)
    (hφ : ∀ x, IsHomSolution p (fun τ => φ τ x) (F x)) :
    ∃ Λ ≥ (1 : ℝ), ∃ α ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∃ ts ≥ (2 : ℝ), ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t₀ ≥ ts, ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Icc 0 (Λ * Real.log t₀)) f (fun z => F (z.1 / t₀) z.2) ∧
        (∀ t ∈ Icc 0 (Λ * Real.log t₀), phaseNorm p (f t) ≤ ENNReal.ofReal C ∧
          phaseNorm p (fun z => f t z - φ t (z.1 / t₀) z.2) ≤ ENNReal.ofReal (δ t₀)) ∧
        phaseNorm p (fun z => f (Λ * Real.log t₀) z - (gasState (F (z.1 / t₀))).gas z.2) ≤
          ENNReal.ofReal (C * t₀ ^ (-α)) ∧
        relEnt (f (Λ * Real.log t₀)) (fun z => (gasState (F (z.1 / t₀))).gas z.2) ≤ ENNReal.ofReal (C * t₀ ^ (-α)) := by
  obtain ⟨Λ, hΛ, α, hα, C, hC, h⟩ := layer_eps H HR hp hF hφ
  obtain ⟨ts, hts, δ, hδ, h1⟩ := pick_delta (fun t e e' ⟨f, k1, k2, k3⟩ he =>
    ⟨f, k1, fun s hs => ⟨(k2 s hs).1, fun h => ((k2 s hs).2 h).mono he⟩, k3⟩) h
  refine ⟨Λ, hΛ, α, hα, C, hC, ts, hts, δ, hδ, fun t₀ ht₀ => ?_⟩
  obtain ⟨hδ0, f, k1, k2, k3, k4⟩ := h1 t₀ ht₀
  have ht0 : 0 < t₀ := by linarith
  have hpα := Real.rpow_pos_of_pos ht0 (-α)
  refine ⟨f, k1, fun t ht => ⟨?_, ?_⟩, ?_, k4⟩
  · exact (LayerAux.pb_iff (by linarith)).mpr (k2 t ht).1
  · exact (LayerAux.pb_iff hδ0).mpr ((k2 t ht).2 hφm)
  · exact (LayerAux.pb_iff (by positivity)).mpr k3

end GasFollowsEuler
