-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux12

@[expose] public section

/-! # Tools for the initial layer, 13: Gaussian tails by a barrier along the free paths -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

set_option maxHeartbeats 4000000 in
/-- The constants for the collision operator near the Maxwellians of the box, for large velocities. -/
lemma res_bound (H : CitedInputs) {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ η > (0 : ℝ), η < 1 / 4 ∧ ∃ R ≥ (1 : ℝ), ∃ ε₂ > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ (u : Vec3 → ℝ) (A b : ℝ), Measurable u →
      0 ≤ A → 0 ≤ b → A + b ≤ ε₂ → (∀ᵐ w, |u w - S.gas w| ≤ A * ang w ^ (-p) + b * Gw (bet B) w) →
        ∀ᵐ v, R ≤ ‖v‖ → |Q u v + nu S.gas v * (u v - S.gas v)| ≤
          nu S.gas v * ((1 - η) * A * ang v ^ (-p) + 1 / 2 * b * Gw (bet B) v) := by
  have hp0 : 0 ≤ p := by linarith
  have hB0 : 0 < B := by linarith
  have hβ := bet_pos hB0
  set β := bet B with hβd
  set T : Vec3 → ℝ := fun u => ang u ^ (-p) with hT
  set G : Vec3 → ℝ := Gw β with hGd
  have hTm : Measurable T := tp_meas p
  have hGm : Measurable G := Gw_meas β
  have hTe : EB p 1 T := tail_eb p
  have hTn : ∀ v, 0 < T v := fun v => tp_pos p v
  have hGn : ∀ v, 0 < G v := fun v => Gw_pos β v
  obtain ⟨η, hη, hη4, R₁, hR₁, hgain⟩ := gain_box H hp hm hB
  obtain ⟨K, hK, hKb⟩ := box_eb hp0 hm hB
  obtain ⟨ν, hν, hνb⟩ := box_nu hp hm hB
  obtain ⟨KM, hKM, hKMb⟩ := mx_le hm hB
  obtain ⟨CG, hCG, hG⟩ := gau_poly hβ hp0
  obtain ⟨CP, hCP, hPP⟩ := Qplus_tail_le H hp
  obtain ⟨Cg, hCg, hgg⟩ := gau_gain hβ
  obtain ⟨C1, hC1, hG1⟩ := gau_poly hβ (q := 1) zero_le_one
  have hJ := Jp_nonneg p
  have hGe : EB p CG G := fun v => by rw [abs_of_pos (hGn v)]; exact hG v
  -- constants
  set c₁ : ℝ := 2 * KM * Cg + KM * C1 * (2 * Jp p * CG) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set c₂ : ℝ := (1 + 2 * CG) * CP + (1 + CG) ^ 2 * (4 * Jp p) + 1 with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  refine ⟨η, hη, hη4, max R₁ (4 * c₁ / ν), hR₁.trans (le_max_left _ _), ν * η / c₂, by positivity, ?_⟩
  intro S hS u A b hu hA hb hAb hd
  set M := S.gas with hM
  have hMm : Measurable M := gas_meas S
  have hMe : EB p K M := hKb S hS
  have hMn : ∀ v, 0 < M v := gas_pos hm hS
  set δ : Vec3 → ℝ := fun w => u w - M w with hδ
  have hδm : Measurable δ := hu.sub hMm
  set U : Vec3 → ℝ := fun w => A * T w + b * G w with hU
  have hUm : Measurable U := (hTm.const_mul A).add (hGm.const_mul b)
  have hUn : ∀ w, 0 ≤ U w := fun w => by have := hTn w; have := hGn w; positivity
  have hUe : EB p (A + b * CG) U := fun w => by
    rw [abs_of_nonneg (hUn w), add_mul]
    refine add_le_add le_rfl ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hG w) hb
  have hMM : ∀ᵐ w, |M w| ≤ M w := Eventually.of_forall fun w => by rw [abs_of_pos (hMn w)]
  -- the terms with `U`
  have t1 : ∀ v, R₁ ≤ ‖v‖ → 4 * c₁ / ν ≤ ‖v‖ → 2 * Qplus M U v + M v * nu U v ≤
      nu M v * ((1 - 2 * η) * A * T v + 1 / 4 * b * G v) := by
    intro v hv1 hv2
    have k1 := Qplus_add_right hp hMm hTm hGm hMe hTe hGe A b v
    have k2 := nu_lin hp hTm hGm hTe hGe A b v
    have k3 := hgain S hS v hv1
    have hav := ang_pos v
    have hνv := hνb S hS v
    have hMv := hKMb _ _ _ (state_box hS) v
    have hTv := hTn v
    have hGv := hGn v
    -- the Gaussian part
    have hM2 : ∀ w, M w ≤ KM * Gw (2 * β) w := fun w => hKMb _ _ _ (state_box hS) w
    have k4 : Qplus M G v ≤ KM * (Cg * G v) := by
      have h2e : EB p CG (Gw (2 * β)) := fun w => by
        rw [abs_of_pos (Gw_pos _ w)]
        refine le_trans ?_ (hG w)
        unfold Gw
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖])
      have i1 := ker_int_ev hp hMm hGm hMe hGe v
      have i2 := ker_int_ev hp (Gw_meas (2 * β)) hGm h2e hGe v
      have l1 : Qplus M G v ≤ KM * Qplus (Gw (2 * β)) G v := by
        rw [Qplus_eq_ker i1, Qplus_eq_ker i2, ← integral_const_mul]
        refine integral_mono i1 (i2.const_mul KM) fun q => ?_
        unfold ker
        have := hGn (wPost v q.1 q.2.1)
        calc _ ≤ ‖v - q.1‖ * (KM * Gw (2 * β) (vPost v q.1 q.2.1) * G (wPost v q.1 q.2.1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM2 _) this.le) (norm_nonneg _)
          _ = _ := by ring
      exact l1.trans (mul_le_mul_of_nonneg_left (hgg v) (by linarith))
    have k5 : nu G v ≤ 2 * Jp p * CG * ang v := (le_abs_self _).trans (nu_le hp hGe.vb v)
    have k6 : M v * ang v ≤ KM * C1 * G v := by
      have l1 : G v * ang v ≤ C1 := by
        have := hG1 v
        rw [Real.rpow_neg hav.le, Real.rpow_one, ← div_eq_mul_inv, le_div_iff₀ hav] at this
        exact this
      have l2 : Gw (2 * β) v = G v * G v := by unfold G Gw; rw [← Real.exp_add]; congr 1; ring
      calc M v * ang v ≤ KM * Gw (2 * β) v * ang v := mul_le_mul_of_nonneg_right (hM2 v) hav.le
        _ = KM * G v * (G v * ang v) := by rw [l2]; ring
        _ ≤ KM * G v * C1 := mul_le_mul_of_nonneg_left l1 (by positivity)
        _ = _ := by ring
    have k7 : 2 * Qplus M G v + M v * nu G v ≤ c₁ * G v := by
      have l1 : M v * nu G v ≤ (KM * C1 * G v) * (2 * Jp p * CG) := by
        calc _ ≤ M v * (2 * Jp p * CG * ang v) := mul_le_mul_of_nonneg_left k5 (hMn v).le
          _ = (M v * ang v) * (2 * Jp p * CG) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right k6 (by positivity)
      rw [hc₁]; nlinarith
    have k8 : c₁ ≤ 1 / 4 * nu M v := by
      have l1 : 4 * c₁ ≤ ‖v‖ * ν := by rwa [div_le_iff₀ hν] at hv2
      have l2 : ‖v‖ * ν ≤ ν * ang v := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_le_ang v) hν.le
      linarith
    have k9 : b * (c₁ * G v) ≤ b * (1 / 4 * nu M v * G v) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k8 hGv.le) hb
    have k10 := mul_le_mul_of_nonneg_left k3 hA
    have k11 := mul_le_mul_of_nonneg_left k7 hb
    rw [k1, k2]
    calc _ = A * (2 * Qplus M T v + M v * nu T v) + b * (2 * Qplus M G v + M v * nu G v) := by ring
      _ ≤ A * ((1 - 2 * η) * nu M v * T v) + b * (1 / 4 * nu M v * G v) := add_le_add k10 (k11.trans k9)
      _ = _ := by ring
  have t2 : ∀ v, Qplus U U v + U v * nu U v ≤ c₂ * (A + b) * (ang v * (A * T v + b * G v)) := by
    intro v
    have hav := ang_pos v
    have hTv := hTn v
    have hGv := hGn v
    have k1 := Qplus_add_right hp hUm hTm hGm hUe hTe hGe A b v
    have k2 : Qplus U T v = A * Qplus T T v + b * Qplus T G v := by
      rw [Qplus_symm U T, Qplus_add_right hp hTm hTm hGm hTe hTe hGe A b v]
    have k3 : Qplus U G v = A * Qplus T G v + b * Qplus G G v := by
      rw [Qplus_symm U G, Qplus_add_right hp hGm hTm hGm hGe hTe hGe A b v, Qplus_symm G T]
    have k4 := hPP v
    have k5 : Qplus T G v ≤ CG * (CP * (ang v * T v)) := by
      have l1 := Qplus_le_ev hp hTm hGm hTe hGe v
      rw [one_mul] at l1
      exact (le_abs_self _).trans (l1.trans (mul_le_mul_of_nonneg_left k4 hCG.le))
    have k6 : nu G v ≤ 2 * Jp p * CG * ang v := (le_abs_self _).trans (nu_le hp hGe.vb v)
    have k7 : Qplus G G v ≤ G v * (2 * Jp p * CG * ang v) := by
      rw [hGd, gau_self]; exact mul_le_mul_of_nonneg_left k6 hGv.le
    have k8 : nu U v ≤ 2 * Jp p * (A + b * CG) * ang v := (le_abs_self _).trans (nu_le hp hUe.vb v)
    rw [k1, k2, k3]
    have k9 : U v * nu U v ≤ (A * T v + b * G v) * (2 * Jp p * (A + b * CG) * ang v) := mul_le_mul_of_nonneg_left k8 (hUn v)
    have e1 : A * (A * Qplus T T v + b * Qplus T G v) + b * (A * Qplus T G v + b * Qplus G G v) ≤
        A * (A * (CP * (ang v * T v)) + b * (CG * (CP * (ang v * T v)))) + b * (A * (CG * (CP * (ang v * T v))) +
          b * (G v * (2 * Jp p * CG * ang v))) := by gcongr
    refine (add_le_add e1 k9).trans ?_
    have hx : 0 ≤ ang v * (A * T v) := by positivity
    have hy : 0 ≤ ang v * (b * G v) := by positivity
    have e2 : A * (A * (CP * (ang v * T v)) + b * (CG * (CP * (ang v * T v)))) + b * (A * (CG * (CP * (ang v * T v))) +
          b * (G v * (2 * Jp p * CG * ang v))) + (A * T v + b * G v) * (2 * Jp p * (A + b * CG) * ang v) =
        ((A + 2 * b * CG) * CP + 2 * Jp p * (A + b * CG)) * (ang v * (A * T v)) +
          (b * (2 * Jp p * CG) + 2 * Jp p * (A + b * CG)) * (ang v * (b * G v)) := by ring
    have f1 : (A + 2 * b * CG) * CP + 2 * Jp p * (A + b * CG) ≤ c₂ * (A + b) := by
      rw [hc₂]
      have g1 : 0 ≤ A * CG * CP := by positivity
      have g2 : 0 ≤ b * CP := by positivity
      have g3 : 0 ≤ Jp p * A := by positivity
      have g4 : 0 ≤ Jp p * b := by positivity
      have g5 : 0 ≤ Jp p * A * CG := by positivity
      have g6 : 0 ≤ Jp p * b * CG := by positivity
      have g7 : 0 ≤ Jp p * A * CG ^ 2 := by positivity
      have g8 : 0 ≤ Jp p * b * CG ^ 2 := by positivity
      nlinarith
    have f2 : b * (2 * Jp p * CG) + 2 * Jp p * (A + b * CG) ≤ c₂ * (A + b) := by
      rw [hc₂]
      have g1 : 0 ≤ (1 + 2 * CG) * CP * (A + b) := by positivity
      have g3 : 0 ≤ Jp p * A := by positivity
      have g4 : 0 ≤ Jp p * b := by positivity
      have g5 : 0 ≤ Jp p * A * CG := by positivity
      have g6 : 0 ≤ Jp p * b * CG := by positivity
      have g7 : 0 ≤ Jp p * A * CG ^ 2 := by positivity
      have g8 : 0 ≤ Jp p * b * CG ^ 2 := by positivity
      nlinarith
    rw [e2]
    calc _ ≤ c₂ * (A + b) * (ang v * (A * T v)) + c₂ * (A + b) * (ang v * (b * G v)) :=
          add_le_add (mul_le_mul_of_nonneg_right f1 hx) (mul_le_mul_of_nonneg_right f2 hy)
      _ = _ := by ring
  -- the estimate
  filter_upwards [Qplus_abs_le hp hMm hδm hMm hUm hMe hUe hMM hd, Qplus_abs_le hp hδm hδm hUm hUm hUe hUe hd hd, hd] with v h1 h2 h3 hv
  have hv1 := (le_max_left _ _).trans hv
  have hv2 := (le_max_right _ _).trans hv
  have hav := ang_pos v
  have hTv := hTn v
  have hGv := hGn v
  obtain ⟨i3, h4⟩ := nu_mono hp hδm hUm hUe hd v
  have hudec : u = fun w => M w + δ w := by ext w; rw [hδ]; ring
  have iMM := ker_int_ev hp hMm hMm hMe hMe v
  have iδM : Integrable (ker δ M v) wsM := by
    obtain ⟨h5, _⟩ : Integrable (ker M δ v) wsM ∧ True := ⟨h1.1, trivial⟩
    have hneg : MeasurePreserving (fun q : Vec3 × Sphere2 => (q.1, (⟨-q.2.1, by simp [Sphere2]⟩ : Sphere2))) wsM wsM :=
      (MeasurePreserving.id _).prod sphereProb_neg_mp
    have h6 := hneg.integrable_comp_of_integrable h5
    refine h6.congr (Eventually.of_forall fun q => ?_)
    have hv' : vPost v q.1 (-q.2.1) = wPost v q.1 q.2.1 := by simp [vPost, wPost, smul_neg, sub_eq_add_neg]
    have hw' : wPost v q.1 (-q.2.1) = vPost v q.1 q.2.1 := by simp [vPost, wPost, smul_neg, sub_eq_add_neg]
    simp only [Function.comp_apply, ker, hv', hw']
    ring
  have hker : ker u u v = fun q => (ker M M v q + ker M δ v q) + (ker δ M v q + ker δ δ v q) := by
    rw [hudec]; ext q; unfold ker; ring
  have e1 : Qplus u u v = Qplus M M v + 2 * Qplus M δ v + Qplus δ δ v := by
    have i1 : Integrable (fun q => ker M M v q + ker M δ v q) wsM := iMM.add h1.1
    have i2 : Integrable (fun q => ker δ M v q + ker δ δ v q) wsM := iδM.add h2.1
    have i12 : Integrable (ker u u v) wsM := by rw [hker]; exact i1.add i2
    have j1 : ∫ q, ker u u v q ∂wsM = (∫ q, (ker M M v q + ker M δ v q) ∂wsM) + ∫ q, (ker δ M v q + ker δ δ v q) ∂wsM := by
      rw [hker]; exact integral_add i1 i2
    rw [Qplus_eq_ker i12, j1, integral_add iMM h1.1, integral_add iδM h2.1, ← Qplus_eq_ker iMM,
      ← Qplus_eq_ker h1.1, ← Qplus_eq_ker iδM, ← Qplus_eq_ker h2.1, Qplus_symm δ M]
    ring
  have e2 : nu u v = nu M v + nu δ v := by
    unfold nu
    rw [← integral_add (nu_int hp hMm hMe.vb v) i3]
    congr 1; ext w; rw [hδ]; ring
  have e3 : Qplus M M v = M v * nu M v := by
    have := Q_maxwellian_eq_zero S.ρ S.θ (S.u • GasFollowsEuler.e1) v
    unfold Q at this
    exact sub_eq_zero.mp this
  have e4 : Q u v + nu M v * (u v - M v) = 2 * Qplus M δ v - M v * nu δ v + (Qplus δ δ v - δ v * nu δ v) := by
    have hδv : u v = M v + δ v := by rw [hδ]; ring
    unfold Q
    rw [e1, e2, e3, hδv]; ring
  have k1 := t1 v hv1 hv2
  have k2 := t2 v
  have hνv := hνb S hS v
  have hUv : |δ v| ≤ U v := h3
  have hνU : 0 ≤ nu U v := (abs_nonneg _).trans h4
  have k3 : |2 * Qplus M δ v - M v * nu δ v| ≤ 2 * Qplus M U v + M v * nu U v := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left h1.2 (by norm_num)
    · rw [abs_mul, abs_of_pos (hMn v)]; exact mul_le_mul_of_nonneg_left h4 (hMn v).le
  have k4 : |Qplus δ δ v - δ v * nu δ v| ≤ Qplus U U v + U v * nu U v := by
    refine (abs_sub _ _).trans (add_le_add h2.2 ?_)
    rw [abs_mul]; exact mul_le_mul hUv h4 (abs_nonneg _) (hUn v)
  have k5 : c₂ * (A + b) * (ang v * (A * T v + b * G v)) ≤ nu M v * (η * A * T v + 1 / 4 * b * G v) := by
    have l1 : c₂ * (A + b) ≤ ν * η := by rw [le_div_iff₀ hc₂0] at hAb; linarith
    have l2 : 0 ≤ A * T v + b * G v := by positivity
    calc _ ≤ ν * η * (ang v * (A * T v + b * G v)) := mul_le_mul_of_nonneg_right l1 (by positivity)
      _ = (ν * ang v) * (η * (A * T v + b * G v)) := by ring
      _ ≤ nu M v * (η * (A * T v + b * G v)) := mul_le_mul_of_nonneg_right hνv (by positivity)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (le_trans (by positivity) hνv)
        have : η * (b * G v) ≤ 1 / 4 * (b * G v) := mul_le_mul_of_nonneg_right hη4.le (by positivity)
        linarith
  rw [e4]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ nu M v * ((1 - 2 * η) * A * T v + 1 / 4 * b * G v) + nu M v * (η * A * T v + 1 / 4 * b * G v) :=
        add_le_add (k3.trans k1) (k4.trans (k2.trans k5))
    _ = _ := by ring

end GasFollowsEuler.LayerAux
