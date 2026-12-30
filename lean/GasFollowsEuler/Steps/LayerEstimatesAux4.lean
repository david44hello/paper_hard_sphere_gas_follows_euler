-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux3

@[expose] public section

/-! # Tools for the initial layer, 4: homogeneous solutions with an arbitrary mean velocity -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- A homogeneous solution, written without `x`. -/
structure HomV (p : ℝ) (φ : ℝ → Vec3 → ℝ) (g₀ : Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry φ)
  nonneg : ∀ t ≥ 0, ∀ v, 0 ≤ φ t v
  bdd : ∀ T ≥ 0, ∃ W : ℝ, ∀ t ∈ Icc 0 T, VB p W (φ t)
  init : φ 0 =ᵐ[volume] g₀
  mild : ∀ᵐ v : Vec3, ∀ t ≥ 0, IntervalIntegrable (fun s => Q (φ s) v) volume 0 t ∧
    φ t v = φ 0 v + ∫ s in (0 : ℝ)..t, Q (φ s) v

lemma ae_vel {P : Vec3 → Prop} : (∀ᵐ z : Phase, P z.2) ↔ ∀ᵐ v : Vec3, P v := by
  constructor
  · intro h
    exact (ae_slice (P := fun z => P z.2) h).exists.choose_spec
  · intro h
    have h1 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3))).ae h
    rw [← Measure.volume_eq_prod] at h1
    exact h1

lemma pb_vel {p A : ℝ} {g : Vec3 → ℝ} : PB p A (fun z => g z.2) ↔ VB p A g :=
  ae_vel (P := fun v => |g v| ≤ A * ang v ^ (-p))

lemma homV_iff {p : ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} : IsHomSolution p φ g₀ ↔ HomV p φ g₀ := by
  constructor
  · intro h
    refine ⟨?_, fun t ht v => h.nonneg t ht (0, v), fun T hT => ?_, ae_vel.mp h.init, ?_⟩
    · exact h.meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd) :
        Measurable fun q : ℝ × Vec3 => (q.1, ((0 : ℝ), q.2)))
    · obtain ⟨W, hW⟩ := h.bounded T hT
      exact ⟨max W 0, fun t ht => pb_vel.mp (pb_of_le (hW t ht))⟩
    · have h1 := h.mild
      simp only [inv_one, one_mul] at h1
      exact ae_vel.mp h1
  · intro h
    refine ⟨?_, fun t ht z => h.nonneg t ht z.2, fun T hT => ?_, ae_vel.mpr h.init, ?_⟩
    · exact h.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    · obtain ⟨W, hW⟩ := h.bdd T hT
      exact ⟨W, fun t ht => (pb_iff (hW t ht).nonneg).mpr (pb_vel.mpr (hW t ht))⟩
    · simp only [inv_one, one_mul]
      exact ae_vel.mpr h.mild

lemma ae_add {P : Vec3 → Prop} (h : ∀ᵐ v, P v) (c : Vec3) : ∀ᵐ v : Vec3, P (v + c) :=
  (measurePreserving_add_right (volume : Measure Vec3) c).quasiMeasurePreserving.ae h

/-- The factor for the norm after a shift of the velocity by at most `R`. -/
noncomputable def shK (p R : ℝ) : ℝ := Real.sqrt (2 + 2 * R ^ 2) ^ p

lemma shK_ge {p R : ℝ} (hp : 0 ≤ p) : 1 ≤ shK p R :=
  Real.one_le_rpow (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg R])) hp

lemma VB.shift {p A R : ℝ} (hp : 0 ≤ p) {g : Vec3 → ℝ} (h : VB p A g) {c : Vec3} (hc : ‖c‖ ≤ R) :
    VB p (shK p R * A) (fun v => g (v + c)) := by
  have hA := h.nonneg
  filter_upwards [ae_add h c] with v hv
  refine hv.trans ?_
  have h1 : ang v ≤ Real.sqrt (2 + 2 * R ^ 2) * ang (v + c) := by
    have h2 := ang_add_le_mul (v + c) (-c)
    rw [add_neg_cancel_right, norm_neg] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (ang_pos _).le)
    have := pow_le_pow_left₀ (norm_nonneg c) hc 2
    linarith
  have hs : 0 < Real.sqrt (2 + 2 * R ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h3 : ang (v + c) ^ (-p) ≤ shK p R * ang v ^ (-p) := by
    unfold shK
    rw [Real.rpow_neg (ang_pos _).le, Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p), inv_mul_le_iff₀ (Real.rpow_pos_of_pos (ang_pos _) p),
      mul_comm, ← Real.mul_rpow hs.le (ang_pos _).le]
    exact Real.rpow_le_rpow (ang_pos v).le h1 hp
  calc _ ≤ A * (shK p R * ang v ^ (-p)) := mul_le_mul_of_nonneg_left h3 hA
    _ = _ := by ring

lemma HomV.shift {p : ℝ} (hp : 0 ≤ p) {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomV p φ g₀) (c : Vec3) :
    HomV p (fun t v => φ t (v + c)) (fun v => g₀ (v + c)) where
  meas := h.meas.comp (measurable_fst.prodMk (measurable_snd.add_const c))
  nonneg := fun t ht v => h.nonneg t ht _
  bdd := fun T hT => by
    obtain ⟨W, hW⟩ := h.bdd T hT
    exact ⟨_, fun t ht => (hW t ht).shift hp le_rfl⟩
  init := ae_add h.init c
  mild := by
    simp only [Q_comp_add_right]
    exact ae_add h.mild c

/-! ### Conservation laws -/

lemma cons {p CQ : ℝ} (hp : 6 < p) (hC : QConst p CQ) {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomV p φ g₀) {ψ : Vec3 → ℝ}
    (hψ : Measurable ψ) {c : ℝ} (hψb : ∀ v, |ψ v| ≤ c * ang v ^ 2)
    (hinv : ∀ (v w : Vec3) (σ : Sphere2), ψ v + ψ w - ψ (vPost v w σ.1) - ψ (wPost v w σ.1) = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ v, ψ v * φ t v = ∫ v, ψ v * g₀ v := by
  obtain ⟨W, hW⟩ := h.bdd t ht
  have h0t : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht
  have hW0 := (hW 0 h0t).nonneg
  have hc : 0 ≤ c := by
    have := (abs_nonneg _).trans (hψb 0)
    have h1 := ang_pos (0 : Vec3)
    by_contra hc
    nlinarith [mul_pos_of_neg_of_neg (not_le.mp hc) (neg_neg_of_pos (pow_pos h1 2))]
  have hφm : ∀ s, Measurable (φ s) := fun s => h.meas.comp (measurable_const.prodMk measurable_id)
  have hQm : Measurable (fun q : ℝ × Vec3 => Q (φ q.1) q.2) := by
    have hu : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => φ s z.2) :=
      h.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have h1 := (QQ_meas hu hu).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd) :
        Measurable fun q : ℝ × Vec3 => (q.1, ((0 : ℝ), q.2)))
    have e : (fun q : ℝ × Vec3 => Q (φ q.1) q.2) = (fun q : ℝ × Phase => QQ (fun z => φ q.1 z.2) (fun z => φ q.1 z.2) q.2) ∘
        (fun q : ℝ × Vec3 => (q.1, ((0 : ℝ), q.2))) := by
      ext q; exact Q_eq_bilin _ _
    rw [e]; exact h1
  have hFm : Measurable (fun q : ℝ × Vec3 => ψ q.2 * Q (φ q.1) q.2) := (hψ.comp measurable_snd).mul hQm
  have hFi : Integrable (fun q : ℝ × Vec3 => ψ q.2 * Q (φ q.1) q.2) ((volume.restrict (Icc 0 t)).prod volume) := by
    have h1 : Integrable (fun v : Vec3 => c * (CQ * W * W) * ang v ^ (-(p - 3))) volume :=
      (integrable_ang_rpow_neg (by linarith)).const_mul _
    have h2 : Integrable (fun q : ℝ × Vec3 => c * (CQ * W * W) * ang q.2 ^ (-(p - 3))) ((volume.restrict (Icc 0 t)).prod volume) :=
      h1.comp_snd _
    refine h2.mono' hFm.aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hFm.norm
      (((tp_meas (p - 3)).comp measurable_snd).const_mul _))).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    filter_upwards [hC.2 W W (φ s) (φ s) (hφm s) (hφm s) (hW s hs) (hW s hs)] with v hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Q_eq_bilin]
    calc _ ≤ (c * ang v ^ 2) * (CQ * W * W * (ang v * ang v ^ (-p))) :=
          mul_le_mul (hψb v) hv (abs_nonneg _) ((abs_nonneg _).trans (hψb v))
      _ = c * (CQ * W * W) * (ang v ^ 3 * ang v ^ (-p)) := by ring
      _ = c * (CQ * W * W) * ang v ^ (-(p - 3)) := by rw [show -(p - 3) = (3 : ℕ) + -p by push_cast; ring, Real.rpow_add (ang_pos v), Real.rpow_natCast]
  have hz : ∀ s ∈ Icc 0 t, ∫ v, ψ v * Q (φ s) v = 0 := by
    intro s hs
    have h1 := (integral_mul_Q_eq_quarter hp hW0 hc (hφm s) hψ (h.nonneg s hs.1) ((vb_iff hW0).mpr (hW s hs)) hψb).2.2
    rw [h1]
    simp only [hinv, mul_zero, zero_mul, integral_zero]
  have hswap := integral_integral_swap (f := fun (s : ℝ) (v : Vec3) => ψ v * Q (φ s) v) hFi
  have hL : (∫ s in Icc 0 t, ∫ v, ψ v * Q (φ s) v) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ)) (fun s hs => hz s hs)]; simp
  rw [hL] at hswap
  have h1 : ∫ v, ψ v * φ t v = (∫ v, ψ v * φ 0 v) + ∫ v, ∫ s in Icc 0 t, ψ v * Q (φ s) v := by
    rw [← integral_add (mom_int hp (hφm 0) (hW 0 h0t) hψ hψb).1 hFi.integral_prod_right]
    refine integral_congr_ae ?_
    filter_upwards [h.mild] with v hv
    rw [(hv t ht).2, mul_add, integral_const_mul, intervalIntegral.integral_of_le ht,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [h1, ← hswap, add_zero]
  refine integral_congr_ae ?_
  filter_upwards [h.init] with v hv
  rw [hv]

lemma hom_params {p CQ : ℝ} (hp : 6 < p) (hC : QConst p CQ) {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomV p φ g₀)
    (hg : Measurable g₀) {A : ℝ} (hb : VB p A g₀) {t : ℝ} (ht : 0 ≤ t) :
    dens (φ t) = dens g₀ ∧ meanV (φ t) = meanV g₀ ∧ tempV (φ t) = tempV g₀ := by
  obtain ⟨W, hW⟩ := h.bdd t ht
  have hφm : Measurable (φ t) := h.meas.comp (measurable_const.prodMk measurable_id)
  have hsum := vPost_add_wPost
  have h1 : dens (φ t) = dens g₀ := by
    have := cons hp hC h (measurable_const (a := (1 : ℝ))) (c := 1) one_le' (fun v w σ => by ring) ht
    simpa [dens] using this
  have h2 : meanV (φ t) = meanV g₀ := by
    ext i
    rw [meanV_apply hp hφm (hW t (right_mem_Icc.mpr ht)) i, meanV_apply hp hg hb i, h1,
      cons hp hC h (meas_coord i) (coord_le i) (fun v w σ => by
        have := congrArg (fun u : Vec3 => u i) (hsum v w σ.1)
        simp only [PiLp.add_apply] at this; linarith) ht]
  refine ⟨h1, h2, ?_⟩
  unfold tempV
  rw [h1, h2]
  congr 1
  refine cons hp hC h (ψ := fun v => ‖v - meanV g₀‖ ^ 2) (by fun_prop) (c := 2 + 2 * ‖meanV g₀‖ ^ 2) (fun v => ?_) (fun v w σ => ?_) ht
  · rw [abs_of_nonneg (sq_nonneg _), ang_sq]
    have := norm_sub_le v (meanV g₀)
    nlinarith [norm_nonneg (v - meanV g₀), norm_nonneg v, norm_nonneg (meanV g₀), sq_nonneg (‖v‖ - ‖meanV g₀‖),
      mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖meanV g₀‖)]
  · have e1 : vPost v w σ.1 - meanV g₀ = vPost (v - meanV g₀) (w - meanV g₀) σ.1 := by
      unfold vPost; simp only [sub_sub_sub_cancel_right]; module
    have e2 : wPost v w σ.1 - meanV g₀ = wPost (v - meanV g₀) (w - meanV g₀) σ.1 := by
      unfold wPost; simp only [sub_sub_sub_cancel_right]; module
    rw [e1, e2]
    linarith [norm_sq_vPost_add_wPost (v - meanV g₀) (w - meanV g₀) σ]

/-! ### Reduction to a mean velocity parallel to the axis -/

/-- The part of the mean velocity orthogonal to the axis. -/
noncomputable def perp (g : Vec3 → ℝ) : Vec3 := meanV g - velU g • e1

lemma e1_apply (i : Fin 3) : (e1 : Vec3) i = if i = 0 then 1 else 0 := by unfold e1; rw [stdBasis_apply]

lemma velU_eq {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hb : VB p A g) : velU g = meanV g 0 := by
  rw [meanV_apply hp hg hb 0]; unfold velU massFlux; rw [div_eq_inv_mul]

lemma e1_norm : ‖(e1 : Vec3)‖ = 1 := stdBasis_norm 0

lemma perp_norm {p A B : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hb : VB p A g) (hB : ‖meanV g‖ ≤ B) :
    ‖perp g‖ ≤ 2 * B := by
  unfold perp
  have h1 : |velU g| ≤ B := by
    rw [velU_eq hp hg hb]
    have := PiLp.norm_apply_le (meanV g) 0
    rw [Real.norm_eq_abs] at this; exact this.trans hB
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, e1_norm, mul_one, Real.norm_eq_abs]; linarith

lemma shift_params {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hb : VB p A g) (hd : 0 < dens g) (c : Vec3) :
    dens (fun v => g (v + c)) = dens g ∧ meanV (fun v => g (v + c)) = meanV g - c ∧
      tempV (fun v => g (v + c)) = tempV g := by
  have h1 : dens (fun v => g (v + c)) = dens g := integral_add_right_eq_self (μ := (volume : Measure Vec3)) g c
  have hgm : Measurable (fun v => g (v + c)) := hg.comp (measurable_id.add_const c)
  have hgb := hb.shift (R := ‖c‖) (by linarith) (le_refl ‖c‖)
  have h2 : meanV (fun v => g (v + c)) = meanV g - c := by
    ext i
    rw [meanV_apply hp hgm hgb i, PiLp.sub_apply, meanV_apply hp hg hb i, h1]
    have e : (∫ v : Vec3, v i * g (v + c)) = ∫ v : Vec3, (v i - c i) * g v := by
      rw [← integral_add_right_eq_self (μ := (volume : Measure Vec3)) (fun v : Vec3 => (v i - c i) * g v) c]
      congr 1; ext v; rw [PiLp.add_apply, add_sub_cancel_right]
    have i0 : Integrable (fun v => g v) volume := by
      have := (mom_int hp hg hb (measurable_const (a := (1 : ℝ))) (c := 1) one_le').1
      simpa using this
    have e2 : (∫ v : Vec3, (v i - c i) * g v) = (∫ v : Vec3, v i * g v) - c i * dens g := by
      unfold dens
      rw [← integral_const_mul, ← integral_sub (mom_int hp hg hb (meas_coord i) (coord_le i)).1 (i0.const_mul _)]
      congr 1; ext v; ring
    rw [e, e2]; field_simp
  refine ⟨h1, h2, ?_⟩
  unfold tempV
  rw [h1, h2]
  congr 1
  rw [← integral_add_right_eq_self (μ := (volume : Measure Vec3)) (fun v : Vec3 => ‖v - meanV g‖ ^ 2 * g v) c]
  congr 1; ext v
  rw [show v - (meanV g - c) = v + c - meanV g by abel]

lemma GBox.dens_pos {m B : ℝ} (hm : 0 < m) {g : Vec3 → ℝ} (h : GBox m B g) : 0 < dens g := by linarith [h.1]

/-- The function with the mean velocity parallel to the axis. -/
lemma shift_box {p m B A : ℝ} (hp : 6 < p) (hm : 0 < m) {g : Vec3 → ℝ} (hg : Measurable g) (hb : VB p A g)
    (hbox : GBox m B g) :
    (gasState (fun v => g (v + perp g))).InBox m B ∧
      meanV (fun v => g (v + perp g)) = velU (fun v => g (v + perp g)) • e1 ∧
      ∀ v, (gasState (fun v => g (v + perp g))).gas (v - perp g) = locMax g v := by
  obtain ⟨h1, h2, h3⟩ := shift_params hp hg hb (hbox.dens_pos hm) (perp g)
  have hgm : Measurable (fun v => g (v + perp g)) := hg.comp (measurable_id.add_const _)
  have hgb := hb.shift (R := ‖perp g‖) (by linarith) (le_refl _)
  have h4 : meanV (fun v => g (v + perp g)) = velU g • e1 := by rw [h2]; unfold perp; abel
  have h5 : velU (fun v => g (v + perp g)) = velU g := by
    rw [velU_eq hp hgm hgb, h4, PiLp.smul_apply, e1_apply, if_pos rfl, smul_eq_mul, mul_one]
  obtain ⟨b1, b2, b3, b4, b5⟩ := hbox
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by rw [h4, h5], fun v => ?_⟩
  · change m ≤ dens _; rw [h1]; exact b1
  · change dens _ ≤ B; rw [h1]; exact b2
  · change |velU _| ≤ B
    rw [h5, velU_eq hp hg hb]
    have := PiLp.norm_apply_le (meanV g) 0
    rw [Real.norm_eq_abs] at this; exact this.trans b3
  · change m ≤ tempV _; rw [h3]; exact b4
  · change tempV _ ≤ B; rw [h3]; exact b5
  · change maxwellian (dens _) (velU _ • e1) (tempV _) (v - perp g) = maxwellian (dens g) (meanV g) (tempV g) v
    rw [h1, h3, h5]
    unfold maxwellian
    rw [show v - perp g - velU g • e1 = v - meanV g by unfold perp; abel]

/-- **Relaxation of the homogeneous gas**, for every mean velocity. -/
lemma hom_gen (H : CitedInputs) (HR : HomogeneousInputs) {p m B P : ℝ} (hp : 6 < p) (hm : 0 < m) (hP : 1 ≤ P) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ g₀ : Vec3 → ℝ, Measurable g₀ → (∀ v, 0 ≤ g₀ v) → VB p P g₀ → GBox m B g₀ →
      (∃ φ, HomV p φ g₀) ∧ ∀ φ, HomV p φ g₀ → ∀ t ≥ 0, VB p (C * Real.exp (-lam * t)) (fun v => φ t v - locMax g₀ v) := by
  have hp0 : 0 ≤ p := by linarith
  have hK := shK_ge (R := 2 * B) hp0
  obtain ⟨lam, hlam, C, hC, h⟩ := homogeneous_relaxation H HR (m := m) (B := B) (P := shK p (2 * B) * P) hp hm (by nlinarith)
  refine ⟨lam, hlam, shK p (2 * B) * C, by nlinarith, ?_⟩
  intro g₀ hg h0 hb hbox
  obtain ⟨h1, h2, h3⟩ := shift_box hp hm hg hb hbox
  have hc := perp_norm hp hg hb hbox.2.2.1
  have hgm : Measurable (fun v => g₀ (v + perp g₀)) := hg.comp (measurable_id.add_const _)
  have hV : VelAdm p (shK p (2 * B) * P) (fun v => g₀ (v + perp g₀)) :=
    ⟨hgm, fun v => h0 _, (vb_iff (by nlinarith)).mpr (hb.shift hp0 hc)⟩
  obtain ⟨⟨φ', hφ'⟩, h5⟩ := h _ hV h1 h2
  constructor
  · have h6 := (homV_iff.mp hφ').shift hp0 (-perp g₀)
    simp only [neg_add_cancel_right] at h6
    exact ⟨_, h6⟩
  · intro φ hφ t ht
    have h6 := h5 _ (homV_iff.mpr (hφ.shift hp0 (perp g₀))) t ht
    have h7 := ((vb_iff (by positivity)).mp h6).shift hp0 (c := -perp g₀) (R := 2 * B) (by rwa [norm_neg])
    refine (h7.congr (Eventually.of_forall fun v => ?_)).mono (le_of_eq (by ring))
    dsimp only
    rw [neg_add_cancel_right, ← sub_eq_add_neg, h3 v]

/-- **Relaxation near the Maxwellian**, for every mean velocity. -/
lemma hom_near (H : CitedInputs) (HR : HomogeneousInputs) {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ r₀ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (g₀ : Vec3 → ℝ) (P : ℝ), Measurable g₀ → (∀ v, 0 ≤ g₀ v) →
      VB p P g₀ → GBox m B g₀ → ∃ φ, HomV p φ g₀ ∧ ∀ d ≤ r₀, VB p d (fun v => g₀ v - locMax g₀ v) →
        ∀ t ≥ 0, VB p (C * Real.exp (-lam * t) * d) (fun v => φ t v - locMax g₀ v) := by
  have hp0 : 0 ≤ p := by linarith
  have hK := shK_ge (R := 2 * B) hp0
  have hK0 : 0 < shK p (2 * B) := by linarith
  obtain ⟨lam, hlam, r₀, hr₀, C, hC, h⟩ := homogeneous_near HR (m := m) (B := B) hp hm
  refine ⟨lam, hlam, r₀ / shK p (2 * B), by positivity, shK p (2 * B) * C * shK p (2 * B), ?_, ?_⟩
  · have : 1 ≤ shK p (2 * B) * C := by nlinarith
    nlinarith
  intro g₀ P hg h0 hb hbox
  obtain ⟨_, _, _, _, hG⟩ := hom_gen H HR (m := m) (B := B) (P := max 1 P) hp hm (le_max_left _ _)
  obtain ⟨⟨φ, hφ⟩, _⟩ := hG g₀ hg h0 (hb.mono (le_max_right _ _)) hbox
  refine ⟨φ, hφ, ?_⟩
  intro d hd hdb t ht
  have hd0 := hdb.nonneg
  obtain ⟨h1, h2, h3⟩ := shift_box hp hm hg hb hbox
  have hc := perp_norm hp hg hb hbox.2.2.1
  have hgm : Measurable (fun v => g₀ (v + perp g₀)) := hg.comp (measurable_id.add_const _)
  have hsb := hb.shift hp0 hc
  have hV : VelAdm p (shK p (2 * B) * P) (fun v => g₀ (v + perp g₀)) :=
    ⟨hgm, fun v => h0 _, (vb_iff hsb.nonneg).mpr hsb⟩
  have h4 : VB p (shK p (2 * B) * d) (fun v => g₀ (v + perp g₀) - (gasState (fun v => g₀ (v + perp g₀))).gas v) := by
    refine (hdb.shift hp0 hc).congr (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [← h3, add_sub_cancel_right]
  have h5 : shK p (2 * B) * d ≤ r₀ := by rw [le_div_iff₀ hK0] at hd; linarith
  have h6 := h _ _ ⟨_, hV⟩ h1 h2 (homV_iff.mpr (hφ.shift hp0 (perp g₀))) _ h5 (by positivity)
    ((vb_iff (by positivity)).mpr h4) t ht
  have h7 := ((vb_iff (by positivity)).mp h6).shift hp0 (c := -perp g₀) (R := 2 * B) (by rwa [norm_neg])
  refine (h7.congr (Eventually.of_forall fun v => ?_)).mono (le_of_eq (by ring))
  dsimp only
  rw [neg_add_cancel_right, ← sub_eq_add_neg, h3 v]

end GasFollowsEuler.LayerAux
