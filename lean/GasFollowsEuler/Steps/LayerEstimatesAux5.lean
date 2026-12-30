-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux4

@[expose] public section

/-! # Tools for the initial layer, 5: the collision frequency, stability near a Maxwellian -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma ang_le_one_add (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [ang_sq]; nlinarith [norm_nonneg v]

/-- **A lower bound for the collision frequency** in terms of the density and the norm. -/
lemma nu_low {p ρ₀ A : ℝ} (hp : 6 < p) (hρ : 0 < ρ₀) (hA : 1 ≤ A) : ∃ ν > (0 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) →
    VB p A g → ρ₀ ≤ dens g → ∀ v, ν * ang v ≤ nu g v := by
  -- a small ball contains at most one half of the mass
  set V₁ : ℝ := (volume (Metric.closedBall (0 : Vec3) 1)).toReal with hV₁
  have hV₁0 : 0 ≤ V₁ := ENNReal.toReal_nonneg
  set r : ℝ := min 1 (ρ₀ / (2 * A * (V₁ + 1))) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hball : ∀ v : Vec3, (volume (Metric.closedBall v r)).toReal ≤ r * V₁ := by
    intro v
    have e : volume (Metric.closedBall v r) = ENNReal.ofReal (r ^ 3) * volume (Metric.closedBall (0 : Vec3) 1) := by
      have h := Measure.addHaar_closedBall_mul (volume : Measure Vec3) v hr0.le (zero_le_one)
      rw [mul_one] at h
      rw [h]; simp
    rw [e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ hV₁0
    calc r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1) hr0.le
      _ = r := mul_one r
  set a : ℝ := r * (ρ₀ / 2) with ha
  have ha0 : 0 < a := by positivity
  set J := Jp p with hJ
  have hJ0 : 0 ≤ J := Jp_nonneg p
  set t : ℝ := a / (2 * (a + A * J)) with ht
  have hden : 0 < a + A * J := by positivity
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    have : 0 ≤ A * J := by positivity
    linarith
  refine ⟨min (a / 2) (t * ρ₀), by positivity, ?_⟩
  intro g hg h0 hb hd v
  have hi0 : Integrable (fun v => g v) volume := by
    have := (mom_int hp hg hb (measurable_const (a := (1 : ℝ))) (c := 1) one_le').1
    simpa using this
  have hi1 := nu_int hp hg hb v
  -- the first bound
  have b1 : a ≤ nu g v := by
    have hS : MeasurableSet (Metric.closedBall v r) := Metric.isClosed_closedBall.measurableSet
    have h1 : ∫ w in Metric.closedBall v r, g w ≤ ρ₀ / 2 := by
      have h2 : ∫ w in Metric.closedBall v r, g w ≤ ∫ _ in Metric.closedBall v r, A := by
        refine setIntegral_mono_ae hi0.integrableOn (integrableOn_const (hs := measure_closedBall_lt_top.ne)) ?_
        filter_upwards [hb] with w hw
        have h3 : ang w ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang w) (by linarith)
        calc g w ≤ |g w| := le_abs_self _
          _ ≤ _ := hw
          _ ≤ A * 1 := mul_le_mul_of_nonneg_left h3 (by linarith)
          _ = A := mul_one A
      rw [setIntegral_const, smul_eq_mul] at h2
      refine h2.trans ?_
      have h4 : r ≤ ρ₀ / (2 * A * (V₁ + 1)) := min_le_right _ _
      have h5 : (volume : Measure Vec3).real (Metric.closedBall v r) ≤ r * V₁ := hball v
      have h6 : r * (2 * A * (V₁ + 1)) ≤ ρ₀ := by rwa [le_div_iff₀ (by positivity)] at h4
      calc _ ≤ r * V₁ * A := mul_le_mul_of_nonneg_right h5 (by linarith)
        _ ≤ ρ₀ / 2 := by nlinarith [mul_pos hr0 (by linarith : 0 < A)]
    have h2 : ρ₀ / 2 ≤ ∫ w in (Metric.closedBall v r)ᶜ, g w := by
      have := integral_add_compl hS hi0
      unfold dens at hd; linarith
    have h3 : r * ∫ w in (Metric.closedBall v r)ᶜ, g w ≤ ∫ w in (Metric.closedBall v r)ᶜ, ‖v - w‖ * g w := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hi0.integrableOn.const_mul r) hi1.integrableOn hS.compl fun w hw => ?_
      refine mul_le_mul_of_nonneg_right ?_ (h0 w)
      rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at hw
      exact hw.le
    have h4 : ∫ w in (Metric.closedBall v r)ᶜ, ‖v - w‖ * g w ≤ nu g v :=
      setIntegral_le_integral hi1 (Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (h0 w))
    calc a ≤ r * ∫ w in (Metric.closedBall v r)ᶜ, g w := mul_le_mul_of_nonneg_left h2 hr0.le
      _ ≤ _ := h3.trans h4
  -- the second bound
  have b2 : ρ₀ * ‖v‖ - A * J ≤ nu g v := by
    have hiw : Integrable (fun w => ‖w‖ * g w) volume := by
      refine (mom_int hp hg hb (by fun_prop : Measurable fun w : Vec3 => ‖w‖) (c := 1) fun w => ?_).1
      rw [abs_of_nonneg (norm_nonneg w)]; have := norm_le_ang w; have := one_le_ang w; nlinarith
    have h1 : ‖v‖ * dens g - ∫ w, ‖w‖ * g w ≤ nu g v := by
      unfold dens nu
      rw [← integral_const_mul, ← integral_sub (hi0.const_mul _) hiw]
      refine integral_mono ((hi0.const_mul _).sub hiw) hi1 fun w => ?_
      dsimp only
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_norm_le v w) (h0 w)
    have h2 : ∫ w, ‖w‖ * g w ≤ A * J := by
      rw [hJ]; unfold Jp
      rw [← integral_const_mul]
      refine integral_mono_ae hiw ((integrable_ang_rpow_neg (by linarith)).const_mul _) ?_
      filter_upwards [hb] with w hw
      rw [← ang_tail]
      calc ‖w‖ * g w ≤ ang w * (A * ang w ^ (-p)) :=
            mul_le_mul (norm_le_ang w) ((le_abs_self _).trans hw) (h0 w) (ang_pos w).le
        _ = _ := by ring
    have h3 := mul_le_mul_of_nonneg_left hd (norm_nonneg v)
    linarith
  have h1 : a / 2 + t * ρ₀ * ‖v‖ ≤ nu g v := by
    have e : t * (a + A * J) = a / 2 := by rw [ht]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left b1 (sub_nonneg.mpr ht1), mul_le_mul_of_nonneg_left b2 ht0.le]
  have hm1 : min (a / 2) (t * ρ₀) ≤ a / 2 := min_le_left _ _
  have hm2 : min (a / 2) (t * ρ₀) ≤ t * ρ₀ := min_le_right _ _
  have hm0 : 0 < min (a / 2) (t * ρ₀) := lt_min (by positivity) (by positivity)
  calc _ ≤ min (a / 2) (t * ρ₀) * (1 + ‖v‖) := mul_le_mul_of_nonneg_left (ang_le_one_add v) hm0.le
    _ = min (a / 2) (t * ρ₀) + min (a / 2) (t * ρ₀) * ‖v‖ := by ring
    _ ≤ a / 2 + t * ρ₀ * ‖v‖ := add_le_add hm1 (mul_le_mul_of_nonneg_right hm2 (norm_nonneg v))
    _ ≤ _ := h1

/-! ### Maxwellians -/

lemma mx_vb {p m B : ℝ} (hp : 0 ≤ p) (hm : 0 < m) (hB : 1 ≤ B) : ∃ C ≥ (1 : ℝ), ∀ (ρ : ℝ) (u : Vec3) (θ : ℝ), PBox m B ρ u θ →
    VB p C (maxwellian ρ u θ) := by
  obtain ⟨K, hK, h⟩ := mx_le hm hB
  obtain ⟨C, hC, h2⟩ := gau_poly (mul_pos two_pos (bet_pos (by linarith : 0 < B))) hp
  refine ⟨max 1 (K * C), le_max_left _ _, fun ρ u θ hbox => Eventually.of_forall fun v => ?_⟩
  have h0 := maxwellian_pos (m0 := ρ) (temp := θ) (by linarith [hbox.1]) (by linarith [hbox.2.2.2.1]) u v
  rw [abs_of_pos h0]
  calc _ ≤ K * (C * ang v ^ (-p)) := (h ρ u θ hbox v).trans (mul_le_mul_of_nonneg_left (h2 v) (by linarith))
    _ = K * C * ang v ^ (-p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (tp_pos p v).le

lemma mx_params {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u : Vec3) :
    dens (maxwellian ρ u θ) = ρ ∧ meanV (maxwellian ρ u θ) = u ∧ tempV (maxwellian ρ u θ) = θ := by
  have h1 : dens (maxwellian ρ u θ) = ρ := integral_maxwellian hθ u
  have h2 : meanV (maxwellian ρ u θ) = u := by
    unfold meanV
    rw [h1, integral_maxwellian_smul hθ u, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  refine ⟨h1, h2, ?_⟩
  unfold tempV
  rw [h1, h2, integral_maxwellian_norm_sub_sq hθ u]
  field_simp

lemma mx_locMax {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u : Vec3) : locMax (maxwellian ρ u θ) = maxwellian ρ u θ := by
  obtain ⟨h1, h2, h3⟩ := mx_params hρ hθ u
  unfold locMax
  rw [h1, h2, h3]

lemma mx_box {m B ρ θ : ℝ} (hm : 0 < m) {u : Vec3} (h : PBox m B ρ u θ) : GBox m B (maxwellian ρ u θ) := by
  obtain ⟨h1, h2, h3⟩ := mx_params (ρ := ρ) (θ := θ) (by linarith [h.1]) (by linarith [h.2.2.2.1]) u
  unfold GBox
  rw [h1, h2, h3]; exact h

lemma state_box {m B : ℝ} {S : State} (h : S.InBox m B) : PBox m B S.ρ (S.u • e1) S.θ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, ?_, h4, h5⟩
  rw [norm_smul, e1_norm, mul_one, Real.norm_eq_abs]; exact h3

/-- **Stability near a Maxwellian of the box**: the homogeneous solution stays near it for all times, and it converges to its
own Maxwellian with a constant times the distance at the beginning. -/
lemma hom_stab (H : CitedInputs) (HR : HomogeneousInputs) {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (hm1 : m ≤ 1) (hB : 1 ≤ B) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ r > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (S : State) (g₀ : Vec3 → ℝ) (d : ℝ), S.InBox m B → Measurable g₀ →
      (∀ v, 0 ≤ g₀ v) → VB p d (fun v => g₀ v - S.gas v) → d ≤ r → GBox (m / 2) (2 * B) g₀ ∧
        (∀ v, |locMax g₀ v - S.gas v| ≤ C * d * ang v ^ (-p)) ∧
        ∃ φ, HomV p φ g₀ ∧ (∀ t ≥ 0, VB p (C * d) (fun v => φ t v - S.gas v)) ∧
          ∀ d' ≤ r, VB p d' (fun v => g₀ v - locMax g₀ v) → ∀ t ≥ 0,
            VB p (C * Real.exp (-lam * t) * d') (fun v => φ t v - locMax g₀ v) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨r₁, hr₁, C₁, hC₁, h1⟩ := lm_lip hp hm hm1 hB
  obtain ⟨lam, hlam, r₂, hr₂, C₂, hC₂, h2⟩ := hom_near H HR (p := p) (m := m / 2) (B := 2 * B) hp (by linarith)
  obtain ⟨C₃, hC₃, h3⟩ := mx_vb (p := p) hp0 hm hB
  obtain ⟨C₄, hC₄, h4⟩ := gau_poly (bet_pos (by linarith : 0 < 2 * B)) hp0
  set K := 1 + C₁ * C₄ with hK
  have hK1 : 1 ≤ K := by have : 0 < C₁ * C₄ := by positivity
                         linarith
  refine ⟨lam, hlam, min (min r₁ r₂) (r₂ / K), by positivity, K + C₂ * K, by nlinarith, ?_⟩
  intro S g₀ d hS hg h0 hd hdr
  have hd0 := hd.nonneg
  have hSb := state_box hS
  have hSg : VB p C₃ S.gas := h3 _ _ _ hSb
  have hSm : Measurable S.gas := mx_meas _ _ _
  have hgb : VB p (d + C₃) g₀ := (hd.add hSg).congr (Eventually.of_forall fun v => by ring)
  have hdr1 : d ≤ r₁ := hdr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdr2 : d ≤ r₂ / K := hdr.trans (min_le_right _ _)
  obtain ⟨h5, h6⟩ := h1 g₀ S.gas (d + C₃) d hg hSm hgb (hSg.mono (by linarith)) (mx_box hm hSb) hd hdr1
  have hSl : locMax S.gas = S.gas := mx_locMax (by linarith [hSb.1]) (by linarith [hSb.2.2.2.1]) _
  rw [hSl] at h6
  have h7 : ∀ v, |locMax g₀ v - S.gas v| ≤ C₁ * C₄ * d * ang v ^ (-p) := fun v => by
    refine (h6 v).trans ?_
    calc _ ≤ C₁ * d * (C₄ * ang v ^ (-p)) := mul_le_mul_of_nonneg_left (h4 v) (by positivity)
      _ = _ := by ring
  have h7' : VB p (C₁ * C₄ * d) (fun v => locMax g₀ v - S.gas v) := Eventually.of_forall h7
  obtain ⟨φ, hφ, h8⟩ := h2 g₀ _ hg h0 hgb h5
  refine ⟨h5, fun v => (h7 v).trans (mul_le_mul_of_nonneg_right ?_ (tp_pos p v).le), φ, hφ, fun t ht => ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ hd0
    have : 0 ≤ C₂ * K := by positivity
    linarith
  · have h9 : VB p (K * d) (fun v => g₀ v - locMax g₀ v) :=
      ((hd.sub h7').congr (Eventually.of_forall fun v => by ring)).mono (by rw [hK]; ring_nf; rfl)
    have h10 : K * d ≤ r₂ := by rw [le_div_iff₀ (by linarith)] at hdr2; linarith
    have h11 := h8 _ h10 h9 t ht
    refine ((h11.add h7').congr (Eventually.of_forall fun v => by ring)).mono ?_
    have h12 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam.1])
    have h13 : C₂ * Real.exp (-lam * t) * (K * d) ≤ C₂ * 1 * (K * d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by linarith)) (by positivity)
    rw [hK] at h13 ⊢
    nlinarith
  · intro d' hd' hdb t ht
    have hd'0 := hdb.nonneg
    refine (h8 d' (hd'.trans ((min_le_left _ _).trans (min_le_right _ _))) hdb t ht).mono ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hd'0
    nlinarith

end GasFollowsEuler.LayerAux
