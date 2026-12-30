-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerAux1

public import GasFollowsEuler.Steps.LayerEstimatesAux18

@[expose] public section

/-! # Tools for Theorem 1.1: the time after the layer -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma tendsto_zero_of {α : Type*} {l : Filter α} {u : α → ℝ≥0∞} (h : ∀ κ > (0 : ℝ), ∀ᶠ x in l, u x ≤ ENNReal.ofReal κ) :
    Tendsto u l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases ht : η = ⊤
  · rw [ht]; exact Eventually.of_forall fun _ => le_top
  · have h1 := h η.toReal (ENNReal.toReal_pos hη.ne' ht)
    rwa [ENNReal.ofReal_toReal ht] at h1

/-- The Maxwellians of a flow at one time are measurable in `(x, v)`. -/
lemma flow_gas_meas {U : ℝ → State} {K : ℝ} (h : ∀ x x', stateDist (U x) (U x') ≤ K * |x - x'|) (c : ℝ) :
    Measurable (fun z : Phase => (U (z.1 / c)).gas z.2) := by
  have hc : ∀ {π : State → ℝ}, (∀ S S', |π S - π S'| ≤ stateDist S S') → Continuous fun x => π (U x) := by
    intro π hπ
    refine continuous_iff_continuousAt.mpr fun x => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun y => ((hπ _ _).trans (h y x))) ?_)
    have : Continuous fun y : ℝ => K * |y - x| := by fun_prop
    simpa using this.tendsto x
  have c1 := hc (π := State.ρ) (fun S S' => by unfold stateDist; have := abs_nonneg (S.u - S'.u); have := abs_nonneg (S.θ - S'.θ); linarith)
  have c2 := hc (π := State.u) (fun S S' => by unfold stateDist; have := abs_nonneg (S.ρ - S'.ρ); have := abs_nonneg (S.θ - S'.θ); linarith)
  have c3 := hc (π := State.θ) (fun S S' => by unfold stateDist; have := abs_nonneg (S.ρ - S'.ρ); have := abs_nonneg (S.u - S'.u); linarith)
  have hd : Measurable (fun z : Phase => z.1 / c) := measurable_fst.div_const c
  unfold State.gas
  exact mx_meas_par (c1.measurable.comp hd) (c3.measurable.comp hd) ((c2.measurable.comp hd).smul_const _) measurable_snd

/-- Two Maxwellians of the box in the norm. -/
lemma gas_lip_p {p m B : ℝ} (hp : 0 ≤ p) (hm : 0 < m) (hB : 1 ≤ B) : ∃ C ≥ (1 : ℝ), ∀ S S' : State, S.InBox m B → S'.InBox m B → ∀ v,
    |S.gas v - S'.gas v| ≤ C * stateDist S S' * ang v ^ (-p) := by
  obtain ⟨C, hC, h⟩ := gas_lip hm hB
  obtain ⟨CG, hCG, hG⟩ := gau_poly (bet_pos (by linarith : 0 < B)) hp
  refine ⟨max 1 (C * CG), le_max_left _ _, fun S S' hS hS' v => ?_⟩
  have hd : 0 ≤ stateDist S S' := by unfold stateDist; positivity
  refine (h S S' hS hS' v).trans ?_
  calc _ ≤ C * stateDist S S' * (CG * ang v ^ (-p)) := mul_le_mul_of_nonneg_left (hG v) (by positivity)
    _ = C * CG * stateDist S S' * ang v ^ (-p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hd) (tp_pos p v).le

/-- **After the layer the gas is near the flow at all times.** -/
lemma after_layer (H : CitedInputs) {p P T L₀ : ℝ} {U : ℝ → ℝ → State} (hp : 6 < p) (hP : 1 ≤ P) (hU : IsSmoothFlow T L₀ U)
    {Λ W : ℝ} (hΛ : 0 < Λ) (hW : 0 ≤ W) {h' i₀ : ℝ → ℝ} (hh' : Tendsto h' atTop (𝓝 0)) (hi₀ : Tendsto i₀ atTop (𝓝 0)) (κ : ℝ) (hκ : 0 < κ) :
    ∃ ts ≥ (2 : ℝ), ∀ t₀ ≥ ts, ∀ (g : ℝ → Phase → ℝ) (d : Phase → ℝ),
      IsSolution 1 p (t₀ + Λ * Real.log t₀) (Icc (t₀ + Λ * Real.log t₀) ((1 + T) * t₀)) g d →
      (∀ t ∈ Icc (t₀ + Λ * Real.log t₀) ((1 + T) * t₀), PB p W (g t)) → PB p P d →
      relEnt d (scaledFlowGas U t₀ (t₀ + Λ * Real.log t₀)) ≤ ENNReal.ofReal (h' t₀) →
      PB p (i₀ t₀) (fun z => d z - (U 0 (z.1 / t₀)).gas z.2) →
        ∀ t ∈ Icc (t₀ + Λ * Real.log t₀) ((1 + T) * t₀), PB p κ (fun z => g t z - scaledFlowGas U t₀ t z) := by
  have hp0 : 0 ≤ p := by linarith
  have hT := hU.T_pos
  obtain ⟨m, B, K, hm, hm1, hB, hK, hbox, hlip, hconst⟩ := flow_bounds hU
  obtain ⟨tsf, htsf, Wf, hWf, Cf, hCf, α₂, hα₂, _, _, h3⟩ := scaled_flow H (P := P) (h := 0) hp hP le_rfl hU
  obtain ⟨T₂, hT₂, η, hη, ts', hts', h4⟩ := h3 κ hκ
  obtain ⟨Cg, hCg, hgl⟩ := gas_lip_p hp0 hm hB
  obtain ⟨KM, hKM, hKMb⟩ := box_eb hp0 hm hB
  obtain ⟨ν, hν, hνb⟩ := box_nu hp hm hB
  obtain ⟨ℓ, CS, hLS⟩ := exists_LS H (p := p) (W := W + KM) (ν := ν / 2) hp (by linarith) (by linarith)
  have hℓ := hLS.1
  have hCS := hLS.2.1
  have hℓ0 : 0 < ℓ := by linarith
  set E : ℝ := CS * Real.exp (CS * T₂) with hE
  have hE0 : 0 < E := by positivity
  -- the smallness
  have hlim : Tendsto (fun t₀ : ℝ => 2 * (E * (i₀ t₀ + Cg * K * (Λ * (Real.log t₀ / t₀) + ℓ * (1 / t₀)))) + Cg * K * ((T₂ + 1) * (1 / t₀)))
      atTop (𝓝 (2 * (E * (0 + Cg * K * (Λ * 0 + ℓ * 0))) + Cg * K * ((T₂ + 1) * 0))) := by
    have l1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      have := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
      simpa using this
    have l2 : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    exact (((hi₀.add (((l1.const_mul Λ).add (l2.const_mul ℓ)).const_mul (Cg * K))).const_mul E).const_mul 2).add
      ((l2.const_mul (T₂ + 1)).const_mul (Cg * K))
  simp only [mul_zero, add_zero] at hlim
  have hloglim : Tendsto (fun x : ℝ => Λ * (Real.log x / x)) atTop (𝓝 (Λ * 0)) := by
    have := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    exact (by simpa using this : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0)).const_mul Λ
  rw [mul_zero] at hloglim
  have hev : ∀ᶠ t₀ : ℝ in atTop, 2 ≤ t₀ ∧ ts' ≤ t₀ ∧ h' t₀ ≤ η ∧
      2 * (E * (i₀ t₀ + Cg * K * (Λ * (Real.log t₀ / t₀) + ℓ * (1 / t₀)))) + Cg * K * ((T₂ + 1) * (1 / t₀)) ≤ κ ∧
      Λ * (Real.log t₀ / t₀) ≤ T / 2 := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ts', hh'.eventually (gt_mem_nhds hη), hlim.eventually (gt_mem_nhds hκ),
      hloglim.eventually (gt_mem_nhds (by linarith : 0 < T / 2))] with x a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3.le, a4.le, a5.le⟩
  obtain ⟨ts, hts⟩ := eventually_atTop.mp hev
  refine ⟨max 2 ts, le_max_left _ _, ?_⟩
  intro t₀ ht₀ g d hg hgb hdP hent hd0 t ht
  obtain ⟨c1, c2, c3, c4, c5⟩ := hts t₀ ((le_max_right _ _).trans ht₀)
  have ht0 : 0 < t₀ := by linarith
  have hlg0 : 0 ≤ Real.log t₀ := Real.log_nonneg (by linarith)
  set t₁ : ℝ := t₀ + Λ * Real.log t₀ with ht₁
  have hs₁ : t₁ / t₀ - 1 = Λ * (Real.log t₀ / t₀) := by rw [ht₁]; field_simp; ring
  have ht₁m : t₁ ∈ Icc t₀ ((1 + T / 2) * t₀) := by
    constructor
    · rw [ht₁]; have : 0 ≤ Λ * Real.log t₀ := by positivity
      linarith
    · have : t₁ = (1 + Λ * (Real.log t₀ / t₀)) * t₀ := by rw [ht₁]; field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have hdb : phaseNorm p d ≤ ENNReal.ofReal P := (pb_iff (by linarith)).mpr hdP
  rcases le_total (t₁ + T₂) t with h5 | h5
  · exact (pb_iff hκ.le).mp (h4 t₀ c2 t₁ ht₁m g d hdb (hent.trans (ENNReal.ofReal_le_ofReal c3)) hg t ⟨h5, ht.2⟩)
  · -- the first time after the layer
    have hsm : ∀ s ∈ Icc t₁ t, s ∈ Icc t₁ ((1 + T) * t₀) := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hIcc : ∀ s ∈ Icc t₁ ((1 + T) * t₀), s / t₀ - 1 ∈ Icc 0 T := fun s hs => by
      constructor
      · have : 1 ≤ s / t₀ := by rw [le_div_iff₀ ht0]; linarith [ht₁m.1, hs.1]
        linarith
      · have : s / t₀ ≤ 1 + T := by rw [div_le_iff₀ ht0]; exact hs.2
        linarith
    have ht₁I : t₁ ∈ Icc t₁ ((1 + T) * t₀) := ⟨le_rfl, ht.1.trans ht.2⟩
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hg' := sol_mono ht.2 hg
    have ht₁t : t₁ ≤ t := ht.1
    refine cover dense_univ fun y _ => ?_
    set S := U (t₁ / t₀ - 1) (y / t₀) with hS
    have hSb : S.InBox m B := hbox _ (hIcc t₁ ht₁I) _
    have hsol := homV_sol (homV_gas hp0 hm hB hSb) (a := t₁) (b := t)
    have hini : PB p (i₀ t₀ + Cg * K * (Λ * (Real.log t₀ / t₀) + ℓ * (1 / t₀))) (fun z => om ℓ y z.1 * (g t₁ z - S.gas z.2)) := by
      filter_upwards [hg.init, hd0] with z k1 k2
      obtain ⟨o1, o2⟩ := (om_ok hℓ y).1 z.1
      have o3 := om_mul hℓ y z.1
      have hT0 := tp_pos p z.2
      rw [k1]
      have k3 := hgl (U 0 (z.1 / t₀)) S (hbox _ h0T _) hSb z.2
      have k4 := hlip 0 h0T (t₁ / t₀ - 1) (hIcc t₁ ht₁I) (z.1 / t₀) (y / t₀)
      have e1 : |0 - (t₁ / t₀ - 1)| = Λ * (Real.log t₀ / t₀) := by
        rw [hs₁, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have e2 : |z.1 / t₀ - y / t₀| = |z.1 - y| * (1 / t₀) := by rw [← sub_div, abs_div, abs_of_pos ht0, mul_one_div]
      rw [e1, e2] at k4
      set sL := Λ * (Real.log t₀ / t₀) with hsL
      have hsL0 : 0 ≤ sL := by positivity
      have k5 : |(U 0 (z.1 / t₀)).gas z.2 - S.gas z.2| ≤ Cg * K * (sL + |z.1 - y| * (1 / t₀)) * ang z.2 ^ (-p) := by
        refine k3.trans (mul_le_mul_of_nonneg_right ?_ hT0.le)
        calc _ ≤ Cg * (K * (sL + |z.1 - y| * (1 / t₀))) := mul_le_mul_of_nonneg_left k4 (by linarith)
          _ = _ := by ring
      have e : om ℓ y z.1 * (d z - S.gas z.2) = om ℓ y z.1 * (d z - (U 0 (z.1 / t₀)).gas z.2) +
          om ℓ y z.1 * ((U 0 (z.1 / t₀)).gas z.2 - S.gas z.2) := by ring
      rw [e, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos o1]; exact (mul_le_of_le_one_left (abs_nonneg _) o2).trans k2
      · rw [abs_mul, abs_of_pos o1]
        have k6 : om ℓ y z.1 * (sL + |z.1 - y| * (1 / t₀)) ≤ sL + ℓ * (1 / t₀) := by
          have l1 : om ℓ y z.1 * sL ≤ sL := mul_le_of_le_one_left hsL0 o2
          have l2 : om ℓ y z.1 * |z.1 - y| ≤ ℓ := by linarith
          have l3 := mul_le_mul_of_nonneg_right l2 (by positivity : 0 ≤ 1 / t₀)
          linarith
        have hCK : 0 ≤ Cg * K := by positivity
        calc _ ≤ om ℓ y z.1 * (Cg * K * (sL + |z.1 - y| * (1 / t₀)) * ang z.2 ^ (-p)) := mul_le_mul_of_nonneg_left k5 o1.le
          _ = Cg * K * (om ℓ y z.1 * (sL + |z.1 - y| * (1 / t₀))) * ang z.2 ^ (-p) := by ring
          _ ≤ Cg * K * (sL + ℓ * (1 / t₀)) * ang z.2 ^ (-p) := by gcongr
    have hc := cmp hp hν hLS ht₁t hg' hsol (fun s hs => (hgb s (hsm s hs)).mono (by linarith))
      (fun s _ => (pb_vel.mpr (hKMb S hSb).vb).mono (by linarith)) (fun s _ => Eventually.of_forall fun _ v => hνb S hSb v)
      (om_ok hℓ y) hini t ⟨ht₁t, le_rfl⟩
    have hi0 := hini.nonneg
    filter_upwards [near_of_om hℓ hc] with z k1 k2
    have k1 := k1 k2
    have hT0 := tp_pos p z.2
    have k3 := hgl S (U (t / t₀ - 1) (z.1 / t₀)) hSb (hbox _ (hIcc t ht) _) z.2
    have k4 := hlip (t₁ / t₀ - 1) (hIcc t₁ ht₁I) (t / t₀ - 1) (hIcc t ht) (y / t₀) (z.1 / t₀)
    have k5 : |t₁ / t₀ - 1 - (t / t₀ - 1)| + |y / t₀ - z.1 / t₀| ≤ (T₂ + 1) * (1 / t₀) := by
      have e1 : t₁ / t₀ - 1 - (t / t₀ - 1) = -((t - t₁) / t₀) := by ring
      rw [e1, abs_neg, abs_of_nonneg (div_nonneg (by linarith) ht0.le), abs_sub_comm, ← sub_div, abs_div, abs_of_pos ht0, ← add_div,
        mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) ht0.le
    have k6 : stateDist S (U (t / t₀ - 1) (z.1 / t₀)) ≤ K * ((T₂ + 1) * (1 / t₀)) := k4.trans (mul_le_mul_of_nonneg_left k5 hK)
    have k7 : |S.gas z.2 - scaledFlowGas U t₀ t z| ≤ Cg * K * ((T₂ + 1) * (1 / t₀)) * ang z.2 ^ (-p) := by
      refine k3.trans (mul_le_mul_of_nonneg_right ?_ hT0.le)
      calc _ ≤ Cg * (K * ((T₂ + 1) * (1 / t₀))) := mul_le_mul_of_nonneg_left k6 (by linarith)
        _ = _ := by ring
    have k8 : CS * Real.exp (CS * (t - t₁)) ≤ E :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
    have e : g t z - scaledFlowGas U t₀ t z = (g t z - S.gas z.2) + (S.gas z.2 - scaledFlowGas U t₀ t z) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add k1 k7).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ c4) hT0.le
    have k9 := mul_le_mul_of_nonneg_right k8 hi0
    linarith

end GasFollowsEuler.LayerAux
