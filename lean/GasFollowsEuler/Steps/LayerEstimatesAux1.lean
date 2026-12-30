-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import BoltzmannRelaxation.Proofs.PartA_Main

public import BoltzmannRelaxation.Proofs.PartG

@[expose] public section

/-! # Tools for the initial layer, 1: weighted bounds almost everywhere, the collision operator and mild derivatives -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `|g(v)| ≤ A ⟨v⟩^{-p}` almost everywhere. -/
def VB (p A : ℝ) (g : Vec3 → ℝ) : Prop := ∀ᵐ v : Vec3, |g v| ≤ A * ang v ^ (-p)

/-- `|g(x, v)| ≤ A ⟨v⟩^{-p}` almost everywhere. -/
def PB (p A : ℝ) (g : Phase → ℝ) : Prop := ∀ᵐ z : Phase, |g z| ≤ A * ang z.2 ^ (-p)

lemma mabs {α : Type*} [MeasurableSpace α] {f : α → ℝ} (h : Measurable f) : Measurable (fun a => |f a|) :=
  continuous_abs.measurable.comp h

lemma tp_pos (p : ℝ) (v : Vec3) : 0 < ang v ^ (-p) := Real.rpow_pos_of_pos (ang_pos v) _

lemma wle_iff {p A y : ℝ} (hA : 0 ≤ A) (v : Vec3) :
    ENNReal.ofReal (ang v ^ p * |y|) ≤ ENNReal.ofReal A ↔ |y| ≤ A * ang v ^ (-p) := by
  rw [ENNReal.ofReal_le_ofReal_iff hA, Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p), mul_comm]

lemma vb_iff {p A : ℝ} (hA : 0 ≤ A) {g : Vec3 → ℝ} : weightedSupENNVel p g ≤ ENNReal.ofReal A ↔ VB p A g := by
  constructor
  · intro h
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|))] with v hv
    exact (wle_iff hA v).mp (hv.trans h)
  · intro h
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with v hv
    exact (wle_iff hA v).mpr hv

lemma pb_iff {p A : ℝ} (hA : 0 ≤ A) {g : Phase → ℝ} : phaseNorm p g ≤ ENNReal.ofReal A ↔ PB p A g := by
  constructor
  · intro h
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))] with z hz
    exact (wle_iff hA z.2).mp (hz.trans h)
  · intro h
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with z hz
    exact (wle_iff hA z.2).mpr hz

lemma pb_of_le {p A : ℝ} {g : Phase → ℝ} (h : phaseNorm p g ≤ ENNReal.ofReal A) : PB p (max A 0) g :=
  (pb_iff (le_max_right _ _)).mp (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

lemma VB.mono {p A B : ℝ} {g : Vec3 → ℝ} (h : VB p A g) (hAB : A ≤ B) : VB p B g := by
  filter_upwards [h] with v hv
  exact hv.trans (mul_le_mul_of_nonneg_right hAB (tp_pos p v).le)

lemma PB.mono {p A B : ℝ} {g : Phase → ℝ} (h : PB p A g) (hAB : A ≤ B) : PB p B g := by
  filter_upwards [h] with v hv
  exact hv.trans (mul_le_mul_of_nonneg_right hAB (tp_pos p v.2).le)

lemma VB.add {p A B : ℝ} {g h : Vec3 → ℝ} (hg : VB p A g) (hh : VB p B h) : VB p (A + B) (fun v => g v + h v) := by
  filter_upwards [hg, hh] with v h1 h2
  rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma VB.sub {p A B : ℝ} {g h : Vec3 → ℝ} (hg : VB p A g) (hh : VB p B h) : VB p (A + B) (fun v => g v - h v) := by
  filter_upwards [hg, hh] with v h1 h2
  rw [add_mul]; exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma PB.add {p A B : ℝ} {g h : Phase → ℝ} (hg : PB p A g) (hh : PB p B h) : PB p (A + B) (fun v => g v + h v) := by
  filter_upwards [hg, hh] with v h1 h2
  rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma PB.sub {p A B : ℝ} {g h : Phase → ℝ} (hg : PB p A g) (hh : PB p B h) : PB p (A + B) (fun v => g v - h v) := by
  filter_upwards [hg, hh] with v h1 h2
  rw [add_mul]; exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma VB.smul {p A : ℝ} {g : Vec3 → ℝ} (hg : VB p A g) (c : ℝ) : VB p (|c| * A) (fun v => c * g v) := by
  filter_upwards [hg] with v h1
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

lemma PB.smul {p A : ℝ} {g : Phase → ℝ} (hg : PB p A g) (c : ℝ) : PB p (|c| * A) (fun v => c * g v) := by
  filter_upwards [hg] with v h1
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

lemma PB.congr {p A : ℝ} {g h : Phase → ℝ} (hg : PB p A g) (hgh : g =ᵐ[volume] h) : PB p A h := by
  filter_upwards [hg, hgh] with v h1 h2
  rw [← h2]; exact h1

lemma VB.congr {p A : ℝ} {g h : Vec3 → ℝ} (hg : VB p A g) (hgh : g =ᵐ[volume] h) : VB p A h := by
  filter_upwards [hg, hgh] with v h1 h2
  rw [← h2]; exact h1

lemma VB.nonneg {p A : ℝ} {g : Vec3 → ℝ} (h : VB p A g) : 0 ≤ A := by
  obtain ⟨v, hv⟩ := h.exists
  by_contra hA
  have h1 : A * ang v ^ (-p) < 0 := mul_neg_of_neg_of_pos (not_le.mp hA) (tp_pos p v)
  linarith [abs_nonneg (g v)]

lemma PB.nonneg {p A : ℝ} {g : Phase → ℝ} (h : PB p A g) : 0 ≤ A := by
  obtain ⟨v, hv⟩ := h.exists
  by_contra hA
  have h1 : A * ang v.2 ^ (-p) < 0 := mul_neg_of_neg_of_pos (not_le.mp hA) (tp_pos p v.2)
  linarith [abs_nonneg (g v)]

/-! ### Slices -/

lemma ae_slice {P : Phase → Prop} (h : ∀ᵐ z : Phase, P z) : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, P (x, v) := by
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod h

lemma ae_of_slice {P : Phase → Prop} (hP : MeasurableSet {z | P z}) (h : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, P (x, v)) :
    ∀ᵐ z : Phase, P z := by
  rw [Measure.volume_eq_prod]
  exact (Measure.ae_prod_iff_ae_ae hP).mpr h

lemma PB.slice {p A : ℝ} {g : Phase → ℝ} (h : PB p A g) : ∀ᵐ x : ℝ, VB p A (fun v => g (x, v)) := ae_slice h

lemma tp_meas (p : ℝ) : Measurable (fun v : Vec3 => ang v ^ (-p)) := measurable_ang.pow_const _

lemma PB.of_slice {p A : ℝ} {g : Phase → ℝ} (hg : Measurable g) (h : ∀ᵐ x : ℝ, VB p A (fun v => g (x, v))) :
    PB p A g :=
  ae_of_slice (P := fun z => |g z| ≤ A * ang z.2 ^ (-p))
    (measurableSet_le (mabs hg) (((tp_meas p).comp measurable_snd).const_mul A)) h

lemma PB.const {p A : ℝ} {g : Vec3 → ℝ} (hg : VB p A g) : PB p A (fun z => g z.2) := by
  have h := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3))).ae hg
  rw [← Measure.volume_eq_prod] at h
  exact h

/-! ### Shifts of the phase space -/

/-- The shift `(x, v) ↦ (x + a v₁ + r, v)`. -/
noncomputable def shE (a r : ℝ) : Phase ≃ᵐ Phase where
  toFun := fun z => (z.1 + a * z.2 0 + r, z.2)
  invFun := fun z => (z.1 + (-a) * z.2 0 - r, z.2)
  left_inv := fun z => Prod.ext (by dsimp only; ring) rfl
  right_inv := fun z => Prod.ext (by dsimp only; ring) rfl
  measurable_toFun := by dsimp only [Equiv.coe_fn_mk]; fun_prop
  measurable_invFun := by dsimp only [Equiv.coe_fn_symm_mk]; fun_prop

lemma shE_mp (a r : ℝ) : MeasurePreserving (shE a r) (volume : Measure Phase) volume := by
  refine ⟨(shE a r).measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (shE a r).measurable hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm ((shE a r).measurable hA), Measure.prod_apply_symm hA]
  congr 1; ext v
  have hAv : MeasurableSet ((fun x : ℝ => ((x, v) : Phase)) ⁻¹' A) :=
    hA.preimage (measurable_id.prodMk measurable_const)
  have h := (measurePreserving_add_right (volume : Measure ℝ) (a * v 0 + r)).measure_preimage hAv.nullMeasurableSet
  rw [← h]
  congr 1; ext x
  simp only [mem_preimage]
  change (x + a * v 0 + r, v) ∈ A ↔ (x + (a * v 0 + r), v) ∈ A
  rw [add_assoc]

lemma ae_shift {P : Phase → Prop} (h : ∀ᵐ z : Phase, P z) (a : ℝ) : ∀ᵐ z : Phase, P (z.1 + a * z.2 0, z.2) := by
  have h1 := (shE_mp a 0).quasiMeasurePreserving.ae h
  filter_upwards [h1] with z hz
  have h2 : shE a 0 z = (z.1 + a * z.2 0, z.2) := by
    change (z.1 + a * z.2 0 + 0, z.2) = _
    rw [add_zero]
  rwa [h2] at hz

lemma ae_trans {P : Phase → Prop} (h : ∀ᵐ z : Phase, P z) (r : ℝ) : ∀ᵐ z : Phase, P (z.1 + r, z.2) := by
  have h1 := (shE_mp 0 r).quasiMeasurePreserving.ae h
  filter_upwards [h1] with z hz
  have h2 : shE 0 r z = (z.1 + r, z.2) := by
    change (z.1 + 0 * z.2 0 + r, z.2) = _
    rw [zero_mul, add_zero]
  rwa [h2] at hz

lemma PB.trans {p A : ℝ} {g : Phase → ℝ} (h : PB p A g) (r : ℝ) : PB p A (fun z => g (z.1 + r, z.2)) :=
  ae_trans (P := fun z => |g z| ≤ A * ang z.2 ^ (-p)) h r

/-- If a measurable property holds at each time almost everywhere, it holds on almost every free path at almost every time. -/
lemma ae_path {a b : ℝ} (P : ℝ × Phase → Prop) (hP : MeasurableSet {q | P q})
    (h : ∀ s ∈ Icc a b, ∀ᵐ z : Phase, P (s, z)) :
    ∀ᵐ z : Phase, ∀ᵐ s ∂(volume.restrict (Icc a b)), P (s, (z.1 + (s - a) * z.2 0, z.2)) := by
  have hm : Measurable (fun q : ℝ × Phase => (q.1, ((q.2.1 + (q.1 - a) * q.2.2 0, q.2.2) : Phase))) := by fun_prop
  have hS : MeasurableSet {q : ℝ × Phase | P (q.1, (q.2.1 + (q.1 - a) * q.2.2 0, q.2.2))} := hP.preimage hm
  refine (Measure.ae_ae_comm (μ := volume.restrict (Icc a b)) (ν := (volume : Measure Phase))
    (p := fun s z => P (s, (z.1 + (s - a) * z.2 0, z.2))) hS).mp ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ae_shift (h s hs) (s - a)

/-! ### Collisions -/

/-- The measure `dw dσ`. -/
noncomputable abbrev wsM : Measure (Vec3 × Sphere2) := (volume : Measure Vec3).prod sphereProb

/-- The integrand of the gain term. -/
noncomputable def ker (g h : Vec3 → ℝ) (v : Vec3) (q : Vec3 × Sphere2) : ℝ :=
  ‖v - q.1‖ * (g (vPost v q.1 q.2.1) * h (wPost v q.1 q.2.1))

lemma vPost_meas (v : Vec3) : Measurable (fun q : Vec3 × Sphere2 => vPost v q.1 q.2.1) := by unfold vPost; fun_prop

lemma wPost_meas (v : Vec3) : Measurable (fun q : Vec3 × Sphere2 => wPost v q.1 q.2.1) := by unfold wPost; fun_prop

lemma ker_meas {g h : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h) (v : Vec3) : Measurable (ker g h v) := by
  unfold ker
  exact (by fun_prop : Measurable fun q : Vec3 × Sphere2 => ‖v - q.1‖).mul
    ((hg.comp (vPost_meas v)).mul (hh.comp (wPost_meas v)))

/-- What holds almost everywhere holds for the velocities after almost every collision. -/
lemma ae_post {P : Vec3 → Prop} (hP : MeasurableSet {v | P v}) (h : ∀ᵐ v : Vec3, P v) :
    ∀ᵐ v : Vec3, ∀ᵐ q ∂wsM, P (vPost v q.1 q.2.1) ∧ P (wPost v q.1 q.2.1) := by
  let Bad : Set Vec3 := {u : Vec3 | ¬ P u}
  have hBad_m : MeasurableSet Bad := hP.compl
  let indBad : Vec3 → ℝ≥0∞ := Bad.indicator (fun _ => (1 : ℝ≥0∞))
  have hind_m : Measurable indBad := measurable_const.indicator hBad_m
  let F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun _ _ v' w' => indBad v' + indBad w'
  have hF_m : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2) :=
    (hind_m.comp (measurable_fst.comp measurable_snd)).add (hind_m.comp (measurable_snd.comp measurable_snd))
  have hexch := collision_exchange_lintegral F hF_m
  have hind0 : ∀ u, P u → indBad u = 0 := fun u hu =>
    Set.indicator_of_notMem (s := Bad) (show ¬ ¬ P u from not_not.mpr hu) _
  have hzero_rhs : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) ∂sphereProb) = 0 := by
    have h1 : ∀ v w : Vec3,
        (∫⁻ _ : Sphere2, ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) ∂sphereProb) =
        ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) := fun v w => by
      rw [lintegral_const, measure_univ, mul_one]
    simp_rw [h1]
    rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
    filter_upwards [h] with v hv
    rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
    filter_upwards [h] with w hw
    simp [hind0 v hv, hind0 w hw]
  have hzero_lhs : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad (vPost v w σ.1) + indBad (wPost v w σ.1)) ∂sphereProb) = 0 :=
    hexch.trans hzero_rhs
  have hjoint : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1 - q.1.2‖ * (indBad (vPost q.1.1 q.1.2 q.2.1) + indBad (wPost q.1.1 q.1.2 q.2.1))) := by
    have hv' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by unfold vPost; fun_prop
    have hw' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by unfold wPost; fun_prop
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ((hind_m.comp hv').add (hind_m.comp hw'))
  have hm_out : Measurable (fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad (vPost v w σ.1) + indBad (wPost v w σ.1)) ∂sphereProb) :=
    (hjoint.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right' (ν := volume)
  filter_upwards [(lintegral_eq_zero_iff hm_out).mp hzero_lhs] with v hv
  have hm_q : Measurable (fun q : Vec3 × Sphere2 =>
      ENNReal.ofReal ‖v - q.1‖ * (indBad (vPost v q.1 q.2.1) + indBad (wPost v q.1 q.2.1))) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ((hind_m.comp (vPost_meas v)).add (hind_m.comp (wPost_meas v)))
  have h0 : ∫⁻ q, ENNReal.ofReal ‖v - q.1‖ * (indBad (vPost v q.1 q.2.1) + indBad (wPost v q.1 q.2.1)) ∂wsM = 0 := by
    rw [lintegral_prod _ hm_q.aemeasurable]; exact hv
  have hne : ∀ᵐ q ∂wsM, v ≠ q.1 := by
    have h1 : ∀ᵐ w : Vec3, v ≠ w := by
      rw [ae_iff]
      have : {a : Vec3 | ¬ v ≠ a} = {v} := by ext a; simp [eq_comm]
      rw [this]; exact measure_singleton v
    exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Vec3)) (ν := sphereProb)).ae h1
  filter_upwards [(lintegral_eq_zero_iff hm_q).mp h0, hne] with q hq hvq
  have hpos : ENNReal.ofReal ‖v - q.1‖ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hvq))).ne'
  have hsum0 := (mul_eq_zero.mp hq).resolve_left hpos
  constructor
  · by_contra hb
    have h1 := (add_eq_zero.mp hsum0).1
    have : indBad (vPost v q.1 q.2.1) = 1 := Set.indicator_of_mem (s := Bad) hb _
    rw [this] at h1; exact one_ne_zero h1
  · by_contra hb
    have h1 := (add_eq_zero.mp hsum0).2
    have : indBad (wPost v q.1 q.2.1) = 1 := Set.indicator_of_mem (s := Bad) hb _
    rw [this] at h1; exact one_ne_zero h1

lemma tail_post (p : ℝ) (hp : 0 ≤ p) (v w : Vec3) (σ : Sphere2) :
    ang (vPost v w σ.1) ^ (-p) * ang (wPost v w σ.1) ^ (-p) ≤ ang w ^ (-p) := by
  have h1 := norm_sq_vPost_add_wPost v w σ
  have h2 : ang w ≤ ang (vPost v w σ.1) * ang (wPost v w σ.1) := by
    refine le_of_sq_le_sq (?_ : ang w ^ 2 ≤ _) (by have := ang_pos (vPost v w σ.1); have := ang_pos (wPost v w σ.1); positivity)
    rw [mul_pow, ang_sq, ang_sq, ang_sq]
    nlinarith [sq_nonneg ‖v‖, mul_nonneg (sq_nonneg ‖vPost v w σ.1‖) (sq_nonneg ‖wPost v w σ.1‖)]
  rw [← Real.mul_rpow (ang_pos _).le (ang_pos _).le]
  exact Real.rpow_le_rpow_of_nonpos (ang_pos w) h2 (by linarith)

lemma ang_tail (p : ℝ) (v : Vec3) : ang v * ang v ^ (-p) = ang v ^ (-(p - 1)) := by
  rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add (ang_pos v), Real.rpow_one]

/-- The number `J = ∫ ⟨w⟩^{1-p} dw`. -/
noncomputable def Jp (p : ℝ) : ℝ := ∫ w : Vec3, ang w ^ (-(p - 1))

lemma Jp_nonneg (p : ℝ) : 0 ≤ Jp p := integral_nonneg fun v => (Real.rpow_pos_of_pos (ang_pos v) _).le

lemma ker_tail_int {p : ℝ} (hp : 6 < p) (v : Vec3) :
    Integrable (ker (fun u => ang u ^ (-p)) (fun u => ang u ^ (-p)) v) wsM := by
  have h1 : Integrable (fun w : Vec3 => 2 * ang v * ang w ^ (-(p - 1))) volume :=
    (integrable_ang_rpow_neg (by linarith)).const_mul _
  have h2 : Integrable (fun q : Vec3 × Sphere2 => 2 * ang v * ang q.1 ^ (-(p - 1))) wsM := h1.comp_fst sphereProb
  refine h2.mono' (ker_meas (tp_meas p) (tp_meas p) v).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  have h3 := tail_post p (by linarith) v q.1 q.2
  have h4 := norm_sub_le_two_ang_mul v q.1
  have h5 := tp_pos p (vPost v q.1 q.2.1)
  have h6 := tp_pos p (wPost v q.1 q.2.1)
  unfold ker
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖v - q.1‖ * (ang (vPost v q.1 q.2.1) ^ (-p) * ang (wPost v q.1 q.2.1) ^ (-p))
      ≤ (2 * ang v * ang q.1) * ang q.1 ^ (-p) :=
        mul_le_mul h4 h3 (by positivity) (by have := ang_pos v; have := ang_pos q.1; positivity)
    _ = 2 * ang v * ang q.1 ^ (-(p - 1)) := by rw [← ang_tail]; ring

lemma nu_int {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hb : VB p A g) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * g w) volume := by
  have h1 : Integrable (fun w : Vec3 => 2 * ang v * A * ang w ^ (-(p - 1))) volume :=
    (integrable_ang_rpow_neg (by linarith)).const_mul _
  refine h1.mono' ((by fun_prop : Measurable fun w : Vec3 => ‖v - w‖).mul hg).aestronglyMeasurable ?_
  filter_upwards [hb] with w hw
  rw [norm_mul, norm_norm, Real.norm_eq_abs]
  have hA := hb.nonneg
  calc ‖v - w‖ * |g w| ≤ (2 * ang v * ang w) * (A * ang w ^ (-p)) :=
        mul_le_mul (norm_sub_le_two_ang_mul v w) hw (abs_nonneg _) (by have := ang_pos v; have := ang_pos w; positivity)
    _ = 2 * ang v * A * ang w ^ (-(p - 1)) := by rw [← ang_tail]; ring

lemma nu_le {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hb : VB p A g) (v : Vec3) :
    |nu g v| ≤ 2 * Jp p * A * ang v := by
  have h1 : Integrable (fun w : Vec3 => 2 * ang v * A * ang w ^ (-(p - 1))) volume :=
    (integrable_ang_rpow_neg (by linarith)).const_mul _
  unfold nu
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h1 ?_).trans (le_of_eq ?_)
  · filter_upwards [hb] with w hw
    rw [norm_mul, norm_norm, Real.norm_eq_abs]
    have hA := hb.nonneg
    calc ‖v - w‖ * |g w| ≤ (2 * ang v * ang w) * (A * ang w ^ (-p)) :=
          mul_le_mul (norm_sub_le_two_ang_mul v w) hw (abs_nonneg _) (by have := ang_pos v; have := ang_pos w; positivity)
      _ = 2 * ang v * A * ang w ^ (-(p - 1)) := by rw [← ang_tail]; ring
  · rw [integral_const_mul]; unfold Jp; ring

lemma ker_int {p A B : ℝ} (hp : 6 < p) {g h : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hgb : VB p A g) (hhb : VB p B h) :
    ∀ᵐ v : Vec3, Integrable (ker g h v) wsM ∧ |Qplus g h v| ≤
      A * B * Qplus (fun u => ang u ^ (-p)) (fun u => ang u ^ (-p)) v := by
  have hA := hgb.nonneg
  have hB := hhb.nonneg
  have h1 := ae_post (P := fun u => |g u| ≤ A * ang u ^ (-p)) (measurableSet_le (mabs hg) ((tp_meas p).const_mul A)) hgb
  have h2 := ae_post (P := fun u => |h u| ≤ B * ang u ^ (-p)) (measurableSet_le (mabs hh) ((tp_meas p).const_mul B)) hhb
  filter_upwards [h1, h2] with v hv1 hv2
  have hT := ker_tail_int hp v
  have hle : ∀ᵐ q ∂wsM, ‖ker g h v q‖ ≤ A * B * ker (fun u => ang u ^ (-p)) (fun u => ang u ^ (-p)) v q := by
    filter_upwards [hv1, hv2] with q h3 h4
    unfold ker
    rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_mul]
    calc ‖v - q.1‖ * (|g (vPost v q.1 q.2.1)| * |h (wPost v q.1 q.2.1)|)
        ≤ ‖v - q.1‖ * ((A * ang (vPost v q.1 q.2.1) ^ (-p)) * (B * ang (wPost v q.1 q.2.1) ^ (-p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3.1 h4.2 (abs_nonneg _) ((abs_nonneg _).trans h3.1)) (norm_nonneg _)
      _ = _ := by ring
  have hi : Integrable (ker g h v) wsM := (hT.const_mul (A * B)).mono' (ker_meas hg hh v).aestronglyMeasurable hle
  refine ⟨hi, ?_⟩
  have e1 : Qplus g h v = ∫ q, ker g h v q ∂wsM := (integral_prod _ hi).symm
  have e2 : Qplus (fun u => ang u ^ (-p)) (fun u => ang u ^ (-p)) v =
      ∫ q, ker (fun u => ang u ^ (-p)) (fun u => ang u ^ (-p)) v q ∂wsM := (integral_prod _ hT).symm
  rw [e1, e2, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hT.const_mul _) hle

lemma Qplus_eq_ker {g h : Vec3 → ℝ} {v : Vec3} (hi : Integrable (ker g h v) wsM) :
    Qplus g h v = ∫ q, ker g h v q ∂wsM := (integral_prod _ hi).symm

lemma vb_tail (p : ℝ) : VB p 1 (fun v => ang v ^ (-p)) :=
  Eventually.of_forall fun v => by rw [abs_of_pos (tp_pos p v), one_mul]

/-- `Q⁺(⟨·⟩^{-p}, ⟨·⟩^{-p}) ≤ C ⟨v⟩^{1-p}`. -/
lemma Qplus_tail_le (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ C ≥ (0 : ℝ), ∀ v : Vec3,
      Qplus (fun u => ang u ^ (-p)) (fun u => ang u ^ (-p)) v ≤ C * (ang v * ang v ^ (-p)) := by
  obtain ⟨η, Cp, hη, hη', hCp, h⟩ := H.gainLoss p hp
  set T : Vec3 → ℝ := fun u => ang u ^ (-p)
  have hT := vb_tail p
  have hTn : ∀ v, 0 ≤ T v := fun v => (tp_pos p v).le
  have hw : weightedSupENNVel p T ≤ ENNReal.ofReal 1 := (vb_iff zero_le_one).mpr hT
  have hN : weightedNormVel p T ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
    rwa [ENNReal.toReal_ofReal zero_le_one] at this
  have hN0 : 0 ≤ weightedNormVel p T := ENNReal.toReal_nonneg
  refine ⟨(1 + Cp) * (2 * Jp p), by have := Jp_nonneg p; positivity, fun v => ?_⟩
  have h1 := h T (tp_meas p) hTn (lt_of_le_of_lt hw ENNReal.ofReal_lt_top) v
  have hnu : nu T v ≤ 2 * Jp p * ang v := by
    have := nu_le hp hT v
    rw [mul_one] at this
    exact (le_abs_self _).trans this
  have hnu0 : 0 ≤ nu T v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hTn w)
  have hset : (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * T w) ≤ nu T v := by
    have hi := nu_int hp (tp_meas p) hT v
    have hpt : ∀ w : Vec3, |w 0 - v 0| * T w ≤ ‖v - w‖ * T w := fun w => by
      refine mul_le_mul_of_nonneg_right ?_ (hTn w)
      have := PiLp.norm_apply_le (v - w) 0
      rw [Real.norm_eq_abs, PiLp.sub_apply] at this
      rwa [abs_sub_comm]
    have hi2 : Integrable (fun w : Vec3 => |w 0 - v 0| * T w) volume := by
      refine hi.mono' ((mabs (by fun_prop : Measurable fun w : Vec3 => w 0 - v 0)).mul (tp_meas p)).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hTn w))]
      exact hpt w
    exact (setIntegral_le_integral hi2 (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hTn w))).trans
      (integral_mono hi2 hi hpt)
  have h2 : ang v ^ p * Qplus T T v ≤ (1 + Cp) * (2 * Jp p * ang v) := by
    refine h1.trans ?_
    have h3 : (1 - η) * nu T v + Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * T w ≤
        (1 + Cp) * (2 * Jp p * ang v) := by nlinarith
    have h4 : 0 ≤ (1 + Cp) * (2 * Jp p * ang v) := by have := Jp_nonneg p; have := ang_pos v; positivity
    calc _ ≤ weightedNormVel p T * ((1 + Cp) * (2 * Jp p * ang v)) := mul_le_mul_of_nonneg_left h3 hN0
      _ ≤ 1 * ((1 + Cp) * (2 * Jp p * ang v)) := mul_le_mul_of_nonneg_right hN h4
      _ = _ := one_mul _
  have hpos := Real.rpow_pos_of_pos (ang_pos v) p
  have h5 : Qplus T T v ≤ (1 + Cp) * (2 * Jp p * ang v) * ang v ^ (-p) := by
    rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h2
  calc _ ≤ _ := h5
    _ = _ := by ring

/-! ### The bilinear operator on the phase space -/

/-- `Q(G, g)` as a function of `(x, v)`. -/
noncomputable def QQ (G g : Phase → ℝ) (z : Phase) : ℝ := Qbilin (fun w => G (z.1, w)) (fun w => g (z.1, w)) z.2

lemma Q_eq_bilin (g : Vec3 → ℝ) (v : Vec3) : Q g v = Qbilin g g v := by unfold Q Qbilin; ring

lemma Qbilin_symm (g h : Vec3 → ℝ) (v : Vec3) : Qbilin g h v = Qbilin h g v := by unfold Qbilin; ring

lemma QQ_symm (g h : Phase → ℝ) : QQ g h = QQ h g := by ext z; exact Qbilin_symm _ _ _

/-- A constant for the bounds of `Q`. -/
def QConst (p CQ : ℝ) : Prop := 0 ≤ CQ ∧ ∀ (A B : ℝ) (g h : Vec3 → ℝ), Measurable g → Measurable h → VB p A g → VB p B h →
  ∀ᵐ v : Vec3, |Qbilin g h v| ≤ CQ * A * B * (ang v * ang v ^ (-p))

lemma exists_QConst (H : CitedInputs) {p : ℝ} (hp : 6 < p) : ∃ CQ : ℝ, QConst p CQ := by
  obtain ⟨C, hC, h⟩ := Qplus_tail_le H hp
  refine ⟨C + 2 * Jp p, by have := Jp_nonneg p; positivity, fun A B g f hg hf hgb hfb => ?_⟩
  have hA := hgb.nonneg
  have hB := hfb.nonneg
  filter_upwards [ker_int hp hg hf hgb hfb, ker_int hp hf hg hfb hgb, hgb, hfb] with v h1 h2 h3 h4
  have hT := h v
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have e1 : |Qplus g f v| ≤ A * B * (C * (ang v * ang v ^ (-p))) := h1.2.trans (mul_le_mul_of_nonneg_left hT hAB)
  have e2 : |Qplus f g v| ≤ A * B * (C * (ang v * ang v ^ (-p))) := by
    refine h2.2.trans ?_
    rw [mul_comm B A]; exact mul_le_mul_of_nonneg_left hT hAB
  have e3 : |g v * nu f v| ≤ A * B * (2 * Jp p * (ang v * ang v ^ (-p))) := by
    rw [abs_mul]
    calc _ ≤ (A * ang v ^ (-p)) * (2 * Jp p * B * ang v) :=
          mul_le_mul h3 (nu_le hp hfb v) (abs_nonneg _) ((abs_nonneg _).trans h3)
      _ = _ := by ring
  have e4 : |f v * nu g v| ≤ A * B * (2 * Jp p * (ang v * ang v ^ (-p))) := by
    rw [abs_mul]
    calc _ ≤ (B * ang v ^ (-p)) * (2 * Jp p * A * ang v) :=
          mul_le_mul h4 (nu_le hp hgb v) (abs_nonneg _) ((abs_nonneg _).trans h4)
      _ = _ := by ring
  unfold Qbilin
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h5 : |Qplus g f v + Qplus f g v - g v * nu f v - f v * nu g v| ≤
      |Qplus g f v| + |Qplus f g v| + |g v * nu f v| + |f v * nu g v| :=
    (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
  nlinarith

lemma Qbilin_sub_left {p A B C : ℝ} (hp : 6 < p) {g g' h : Vec3 → ℝ} (hg : Measurable g) (hg' : Measurable g')
    (hh : Measurable h) (hgb : VB p A g) (hgb' : VB p B g') (hhb : VB p C h) :
    ∀ᵐ v : Vec3, Qbilin (fun w => g w - g' w) h v = Qbilin g h v - Qbilin g' h v := by
  filter_upwards [ker_int hp hg hh hgb hhb, ker_int hp hg' hh hgb' hhb, ker_int hp hh hg hhb hgb,
    ker_int hp hh hg' hhb hgb'] with v h1 h2 h3 h4
  have e1 : ker (fun w => g w - g' w) h v = fun q => ker g h v q - ker g' h v q := by ext q; unfold ker; ring
  have e2 : ker h (fun w => g w - g' w) v = fun q => ker h g v q - ker h g' v q := by ext q; unfold ker; ring
  have f1 : Qplus (fun w => g w - g' w) h v = Qplus g h v - Qplus g' h v := by
    rw [Qplus_eq_ker (by rw [e1]; exact h1.1.sub h2.1), Qplus_eq_ker h1.1, Qplus_eq_ker h2.1, e1]
    exact integral_sub h1.1 h2.1
  have f2 : Qplus h (fun w => g w - g' w) v = Qplus h g v - Qplus h g' v := by
    rw [Qplus_eq_ker (by rw [e2]; exact h3.1.sub h4.1), Qplus_eq_ker h3.1, Qplus_eq_ker h4.1, e2]
    exact integral_sub h3.1 h4.1
  have f3 : nu (fun w => g w - g' w) v = nu g v - nu g' v := by
    unfold nu
    rw [← integral_sub (nu_int hp hg hgb v) (nu_int hp hg' hgb' v)]
    congr 1; ext w; ring
  unfold Qbilin
  rw [f1, f2, f3]; ring

lemma nu_add {p A B : ℝ} (hp : 6 < p) {g g' : Vec3 → ℝ} (hg : Measurable g) (hg' : Measurable g')
    (hgb : VB p A g) (hgb' : VB p B g') (v : Vec3) : nu (fun w => g w + g' w) v = nu g v + nu g' v := by
  unfold nu
  rw [← integral_add (nu_int hp hg hgb v) (nu_int hp hg' hgb' v)]
  congr 1; ext w; ring

lemma Qbilin_smul_left (c : ℝ) (g h : Vec3 → ℝ) (v : Vec3) :
    Qbilin (fun w => c * g w) h v = c * Qbilin g h v := by
  have f1 : Qplus (fun w => c * g w) h v = c * Qplus g h v := by
    unfold Qplus
    rw [← integral_const_mul]; congr 1; ext w
    rw [← integral_const_mul]; congr 1; ext σ; ring
  have f2 : Qplus h (fun w => c * g w) v = c * Qplus h g v := by
    unfold Qplus
    rw [← integral_const_mul]; congr 1; ext w
    rw [← integral_const_mul]; congr 1; ext σ; ring
  have f3 : nu (fun w => c * g w) v = c * nu g v := by
    unfold nu
    rw [← integral_const_mul]; congr 1; ext w; ring
  unfold Qbilin
  rw [f1, f2, f3]; ring

end GasFollowsEuler.LayerAux
