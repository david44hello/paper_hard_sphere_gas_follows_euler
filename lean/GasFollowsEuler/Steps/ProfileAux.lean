-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import BoltzmannRelaxation.Proofs.PartG

public import Mathlib.MeasureTheory.Covering.DensityTheorem

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Solutions that do not depend on `x`: stability in `L¹(⟨v⟩²)` and a measurable choice

`stability` is the estimate behind uniqueness, for two different data. `exists_measurable_version` finds one measurable
function that agrees with a family of integrable functions almost everywhere, by averages over small balls.
`exists_good_version` corrects it on a null set such that the equation holds for almost every `v` at all times.
-/

namespace GasFollowsEuler.Profile

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Functions of `(x, v)` that do not depend on `x` -/

lemma ae_snd_iff {P : Vec3 → Prop} : (∀ᵐ z : Phase ∂volume, P z.2) ↔ ∀ᵐ v : Vec3 ∂volume, P v := by
  constructor
  · intro h
    rw [Measure.volume_eq_prod] at h
    obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
    exact hx
  · intro h
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae h

lemma phaseNorm_snd (p : ℝ) (g : Vec3 → ℝ) : phaseNorm p (fun z => g z.2) = weightedSupENNVel p g := by
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (essSup_le_of_ae_le _ ?_)
  · exact (ae_snd_iff (P := fun v => ENNReal.ofReal (ang v ^ p * |g v|) ≤ weightedSupENNVel p g)).2
      (ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|)) (μ := volume))
  · exact (ae_snd_iff (P := fun v => ENNReal.ofReal (ang v ^ p * |g v|) ≤ phaseNorm p (fun z => g z.2))).1
      (ae_le_essSup (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z.2|)) (μ := volume))

/-- The solution of the homogeneous equation, written without `x`. -/
structure VelSol (p : ℝ) (φ : ℝ → Vec3 → ℝ) (g₀ : Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry φ)
  nonneg : ∀ t ≥ 0, ∀ v, 0 ≤ φ t v
  bounded : ∀ T ≥ 0, ∃ W : ℝ, 0 ≤ W ∧ ∀ t ∈ Icc 0 T, weightedSupENNVel p (φ t) ≤ ENNReal.ofReal W
  init : φ 0 =ᵐ[volume] g₀
  mild : ∀ᵐ v ∂volume, ∀ t ≥ 0, IntervalIntegrable (fun s => Q (φ s) v) volume 0 t ∧
    φ t v = φ 0 v + ∫ s in (0 : ℝ)..t, Q (φ s) v

lemma velSol_of_isHomSolution {p : ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : IsHomSolution p φ g₀) :
    VelSol p φ g₀ where
  meas := h.meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd) :
    Measurable fun q : ℝ × Vec3 => (q.1, ((0 : ℝ), q.2)))
  nonneg := fun t ht v => h.nonneg t ht (0, v)
  bounded := fun T hT => by
    obtain ⟨W, hW⟩ := h.bounded T hT
    refine ⟨max W 0, le_max_right _ _, fun t ht => ?_⟩
    rw [← phaseNorm_snd]
    exact (hW t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  init := (ae_snd_iff (P := fun v => φ 0 v = g₀ v)).1 h.init
  mild := by
    have hm := h.mild
    simp only [inv_one, one_mul] at hm
    exact (ae_snd_iff (P := fun v => ∀ t ≥ 0, IntervalIntegrable (fun s => Q (φ s) v) volume 0 t ∧
      φ t v = φ 0 v + ∫ s in (0 : ℝ)..t, Q (φ s) v)).1 hm

lemma VelSol.isHomSolution {p : ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : VelSol p φ g₀) :
    IsHomSolution p φ g₀ where
  meas := h.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
    Measurable fun q : ℝ × Phase => (q.1, q.2.2))
  nonneg := fun t ht z => h.nonneg t ht z.2
  bounded := fun T hT => by
    obtain ⟨W, _, hW⟩ := h.bounded T hT
    refine ⟨W, fun t ht => ?_⟩
    rw [phaseNorm_snd]
    exact hW t ht
  init := (ae_snd_iff (P := fun v => φ 0 v = g₀ v)).2 h.init
  mild := by
    simp only [inv_one, one_mul]
    exact (ae_snd_iff (P := fun v => ∀ t ≥ 0, IntervalIntegrable (fun s => Q (φ s) v) volume 0 t ∧
      φ t v = φ 0 v + ∫ s in (0 : ℝ)..t, Q (φ s) v)).2 h.mild

/-! ### The norm and integrals with the weight `⟨v⟩²` -/

lemma ae_of_norm_le {p M : ℝ} (hM : 0 ≤ M) {a : Vec3 → ℝ} (h : weightedSupENNVel p a ≤ ENNReal.ofReal M) :
    ∀ᵐ v ∂volume, ang v ^ p * |a v| ≤ M := by
  filter_upwards [ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |a v|)) (μ := volume)] with v hv
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp (hv.trans h)

lemma norm_le_of_ae {p M : ℝ} {a : Vec3 → ℝ} (h : ∀ᵐ v ∂volume, ang v ^ p * |a v| ≤ M) :
    weightedSupENNVel p a ≤ ENNReal.ofReal M := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h] with v hv
  exact ENNReal.ofReal_le_ofReal hv

/-- The integral of `⟨v⟩^(2-p)`. -/
noncomputable def tailC (p : ℝ) : ℝ := ∫ v : Vec3, ang v ^ (-(p - 2))

lemma tailC_nonneg (p : ℝ) : 0 ≤ tailC p := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _

lemma integrable_sq_mul {p C : ℝ} (hp : 5 < p) {d : Vec3 → ℝ} (hd : Measurable d)
    (h : ∀ᵐ v ∂volume, ang v ^ p * |d v| ≤ C) :
    Integrable (fun v => ang v ^ 2 * |d v|) ∧ (∫ v, ang v ^ 2 * |d v|) ≤ C * tailC p := by
  have hdom : Integrable (fun v : Vec3 => C * ang v ^ (-(p - 2))) volume :=
    (integrable_ang_rpow_neg (by linarith : 3 < p - 2)).const_mul C
  have hpt : ∀ᵐ v : Vec3 ∂volume, ang v ^ 2 * |d v| ≤ C * ang v ^ (-(p - 2)) := by
    filter_upwards [h] with v hv
    have hpos : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
    have h1 : |d v| ≤ C * ang v ^ (-p) := by
      rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hv
    have h2 : ang v ^ 2 * ang v ^ (-p) = ang v ^ (-(p - 2)) := by
      rw [← Real.rpow_natCast (ang v) 2, ← Real.rpow_add (ang_pos v)]; congr 1; push_cast; ring
    calc ang v ^ 2 * |d v| ≤ ang v ^ 2 * (C * ang v ^ (-p)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = C * (ang v ^ 2 * ang v ^ (-p)) := by ring
      _ = _ := by rw [h2]
  have hint : Integrable (fun v => ang v ^ 2 * |d v|) := by
    refine hdom.mono' ((measurable_ang.pow_const 2).mul (continuous_abs.measurable.comp hd)).aestronglyMeasurable ?_
    filter_upwards [hpt] with v hv
    rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
  refine ⟨hint, (integral_mono_ae hint hdom hpt).trans_eq ?_⟩
  rw [integral_const_mul]; rfl

lemma integrable_of_ae_bound {p C : ℝ} (hp : 5 < p) {d : Vec3 → ℝ} (hd : Measurable d)
    (h : ∀ᵐ v ∂volume, ang v ^ p * |d v| ≤ C) : Integrable d := by
  refine (integrable_sq_mul hp hd h).1.mono' hd.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (one_le_ang v))

lemma ae_diff_bound {p M : ℝ} (hM : 0 ≤ M) {a b : Vec3 → ℝ} (ha : weightedSupENNVel p a ≤ ENNReal.ofReal M)
    (hb : weightedSupENNVel p b ≤ ENNReal.ofReal M) : ∀ᵐ v ∂volume, ang v ^ p * |a v - b v| ≤ 2 * M := by
  filter_upwards [ae_of_norm_le hM ha, ae_of_norm_le hM hb] with v h1 h2
  have h3 := mul_le_mul_of_nonneg_left (abs_sub (a v) (b v)) (Real.rpow_nonneg (ang_pos v).le p)
  linarith

/-! ### The collision operator -/

lemma measurable_Q_param {α : Type*} [MeasurableSpace α] {g : α → Vec3 → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable fun q : α × Vec3 => Q (g q.1) q.2 := by
  have hm_Qplus : Measurable (fun q : α × Vec3 => Qplus (g q.1) (g q.1) q.2) := by
    have h1 : Measurable (fun q : ((α × Vec3) × Vec3) × Sphere2 =>
        ‖q.1.1.2 - q.1.2‖ * (g q.1.1.1 (vPost q.1.1.2 q.1.2 q.2.1) * g q.1.1.1 (wPost q.1.1.2 q.1.2 q.2.1))) := by
      have ha : Measurable (fun q : ((α × Vec3) × Vec3) × Sphere2 => ‖q.1.1.2 - q.1.2‖) := by fun_prop
      have hb : Measurable (fun q : ((α × Vec3) × Vec3) × Sphere2 => (q.1.1.1, vPost q.1.1.2 q.1.2 q.2.1)) := by
        unfold vPost; fun_prop
      have hc : Measurable (fun q : ((α × Vec3) × Vec3) × Sphere2 => (q.1.1.1, wPost q.1.1.2 q.1.2 q.2.1)) := by
        unfold wPost; fun_prop
      exact ha.mul ((hg.comp hb).mul (hg.comp hc))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hm_nu : Measurable (fun q : α × Vec3 => nu (g q.1) q.2) := by
    have h1 : Measurable (fun q : (α × Vec3) × Vec3 => ‖q.1.2 - q.2‖ * g q.1.1 q.2) := by
      have ha : Measurable (fun q : (α × Vec3) × Vec3 => ‖q.1.2 - q.2‖) := by fun_prop
      have hb : Measurable (fun q : (α × Vec3) × Vec3 => (q.1.1, q.2)) := by fun_prop
      exact ha.mul (hg.comp hb)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_Qplus.sub (hg.mul hm_nu)

lemma measurable_Q_vel {g : Vec3 → ℝ} (hg : Measurable g) : Measurable (fun v => Q g v) := by
  have hg' : Measurable (Function.uncurry fun _ : ℝ => g) := hg.comp measurable_snd
  have h := (measurable_Q_param hg').comp
    (measurable_const.prodMk measurable_id : Measurable fun v : Vec3 => ((0 : ℝ), v))
  simpa only [Function.comp_def] using h

lemma Q_congr_ae {p : ℝ} (hp : 6 < p) {a b : Vec3 → ℝ} (ham : Measurable a) (hbm : Measurable b)
    (ha0 : ∀ v, 0 ≤ a v) (hb0 : ∀ v, 0 ≤ b v) (ha : weightedSupENNVel p a < ⊤) (h : a =ᵐ[volume] b) :
    Q a =ᵐ[volume] Q b := by
  have hb : weightedSupENNVel p b < ⊤ := by
    refine lt_of_le_of_lt (essSup_mono_ae ?_) ha
    filter_upwards [h] with v hv
    rw [hv]
  filter_upwards [Qplus_mono_ae hp ham hbm ha0 hb0 ha hb h.le, Qplus_mono_ae hp hbm ham hb0 ha0 hb ha h.symm.le, h]
    with v h1 h2 h3
  have hnu : nu a v = nu b v := by
    refine integral_congr_ae ?_
    filter_upwards [h] with w hw
    rw [hw]
  unfold Q
  rw [le_antisymm h1 h2, h3, hnu]

lemma measurable_slice {f : ℝ → Vec3 → ℝ} (hf : Measurable (Function.uncurry f)) (s : ℝ) : Measurable (f s) :=
  hf.comp (measurable_const.prodMk measurable_id)

lemma ae_Q_congr {p : ℝ} (hp : 6 < p) {f g : ℝ → Vec3 → ℝ} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hf0 : ∀ s ≥ 0, ∀ v, 0 ≤ f s v) (hg0 : ∀ s ≥ 0, ∀ v, 0 ≤ g s v)
    (hb : ∀ s ≥ 0, weightedSupENNVel p (g s) < ⊤) (h : ∀ s ≥ 0, f s =ᵐ[volume] g s) :
    ∀ᵐ v ∂(volume : Measure Vec3), ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ici 0)), Q (f s) v = Q (g s) v := by
  refine (Measure.ae_ae_comm (μ := (volume : Measure ℝ).restrict (Ici 0)) (ν := (volume : Measure Vec3))
    (p := fun s v => Q (f s) v = Q (g s) v)
    (measurableSet_eq_fun (measurable_Q_param hf) (measurable_Q_param hg))).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  exact (Q_congr_ae hp (measurable_slice hg s) (measurable_slice hf s) (hg0 s hs) (hf0 s hs) (hb s hs)
    (h s hs).symm).symm

/-! ### Stability -/

/-- The constant in the estimate for the difference of two solutions. -/
noncomputable def lipC (p M : ℝ) : ℝ := 4 * M * ∫ v : Vec3, ang v ^ (-(p - 3))

lemma lipC_nonneg {p M : ℝ} (hM : 0 ≤ M) : 0 ≤ lipC p M :=
  mul_nonneg (by positivity) (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)

/-- A bound for the integral of `⟨v⟩² |Q(a, a) - Q(b, b)|`. -/
noncomputable def collC (p M : ℝ) : ℝ≥0∞ :=
  4 * (ENNReal.ofReal (2 * 1 * M * M) * (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))))

lemma collC_lt_top {p M : ℝ} (hp : 6 < p) : collC p M < ⊤ := by
  have h := lintegral_ang_rpow_neg_lt_top (by linarith : 3 < p - 3)
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h) h)

/-- The integrand in the derivative of `∫ ⟨v⟩² |a - b| dv`. -/
noncomputable def diffG (a b : Vec3 → ℝ) (v : Vec3) : ℝ := ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v))

lemma measurable_diffG {a b : Vec3 → ℝ} (ha : Measurable a) (hb : Measurable b) : Measurable (diffG a b) :=
  (measurable_ang.pow_const 2).mul
    ((measurable_sgn0.comp (ha.sub hb)).mul ((measurable_Q_vel ha).sub (measurable_Q_vel hb)))

lemma lintegral_diffG_le {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {a b : Vec3 → ℝ} (ham : Measurable a) (hbm : Measurable b)
    (ha0 : ∀ v, 0 ≤ a v) (hb0 : ∀ v, 0 ≤ b v) (ha : weightedSupENNVel p a ≤ ENNReal.ofReal M)
    (hb : weightedSupENNVel p b ≤ ENNReal.ofReal M) : (∫⁻ v, ‖diffG a b v‖ₑ) ≤ collC p M := by
  refine (lintegral_mono fun v => ?_).trans (lintegral_ang_sq_Q_majorant_le hp hM ham hbm ha0 hb0 ha hb)
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold diffG
  rw [abs_mul, abs_of_nonneg (sq_nonneg (ang v)), abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hQ_abs : ∀ h : Vec3 → ℝ, (∀ w, 0 ≤ h w) → |Q h v| ≤ Qplus h h v + h v * nu h v := by
    intro h hnn
    have h1 : 0 ≤ Qplus h h v :=
      integral_nonneg fun w => integral_nonneg fun σ => mul_nonneg (norm_nonneg _) (mul_nonneg (hnn _) (hnn _))
    have h2 : 0 ≤ h v * nu h v := mul_nonneg (hnn _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hnn _))
    unfold Q
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc |sgn0 (a v - b v)| * |Q a v - Q b v| ≤ 1 * (|Q a v| + |Q b v|) :=
        mul_le_mul (abs_sgn0_le_one _) (abs_sub _ _) (abs_nonneg _) zero_le_one
    _ ≤ _ := by linarith [hQ_abs a ha0, hQ_abs b hb0]

lemma integrable_diffG {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {a b : Vec3 → ℝ} (ham : Measurable a) (hbm : Measurable b)
    (ha0 : ∀ v, 0 ≤ a v) (hb0 : ∀ v, 0 ≤ b v) (ha : weightedSupENNVel p a ≤ ENNReal.ofReal M)
    (hb : weightedSupENNVel p b ≤ ENNReal.ofReal M) : Integrable (diffG a b) :=
  ⟨(measurable_diffG ham hbm).aestronglyMeasurable,
    (lintegral_diffG_le hp hM ham hbm ha0 hb0 ha hb).trans_lt (collC_lt_top hp)⟩

lemma integral_diffG_le {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {a b : Vec3 → ℝ} (ham : Measurable a) (hbm : Measurable b)
    (ha0 : ∀ v, 0 ≤ a v) (hb0 : ∀ v, 0 ≤ b v) (ha : weightedSupENNVel p a ≤ ENNReal.ofReal M)
    (hb : weightedSupENNVel p b ≤ ENNReal.ofReal M) :
    (∫ v, diffG a b v) ≤ lipC p M * ∫ v, ang v ^ 2 * |a v - b v| := by
  let δ : Vec3 → ℝ := fun v => |a v - b v|
  let σ : Vec3 → ℝ := fun v => a v + b v
  have hδ_m : Measurable δ := continuous_abs.measurable.comp (ham.sub hbm)
  have hσ_m : Measurable σ := ham.add hbm
  have hδ_nn : ∀ v, 0 ≤ δ v := fun v => abs_nonneg _
  have hσ_nn : ∀ v, 0 ≤ σ v := fun v => add_nonneg (ha0 v) (hb0 v)
  have hσ_bd : weightedSupENNVel p σ ≤ ENNReal.ofReal (2 * M) := by
    refine norm_le_of_ae ?_
    filter_upwards [ae_of_norm_le hM ha, ae_of_norm_le hM hb] with v h1 h2
    rw [abs_of_nonneg (ha0 v)] at h1
    rw [abs_of_nonneg (hb0 v)] at h2
    rw [abs_of_nonneg (hσ_nn v)]
    dsimp only [σ]; linarith
  have hδ_bd : weightedSupENNVel p δ ≤ ENNReal.ofReal (2 * M) := by
    refine norm_le_of_ae ?_
    filter_upwards [ae_diff_bound hM ha hb] with v hv
    rwa [abs_of_nonneg (hδ_nn v)]
  let ψ : Vec3 → ℝ := fun v => ang v ^ 2
  have hψ_m : Measurable ψ := measurable_ang.pow_const 2
  have hψ_bd : ∀ v, |ψ v| ≤ 1 * ang v ^ 2 := fun v => by
    dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul]
  have h2M : 0 ≤ 2 * M := by linarith
  obtain ⟨hg1, hl1, _, _⟩ := integrable_mul_Qplus_and_loss hp h2M h2M
    zero_le_one hδ_m hσ_m hψ_m hδ_nn hσ_nn hδ_bd hσ_bd hψ_bd
  obtain ⟨_, hl2, _, _⟩ := integrable_mul_Qplus_and_loss hp h2M h2M
    zero_le_one hσ_m hδ_m hψ_m hσ_nn hδ_nn hσ_bd hδ_bd hψ_bd
  have hI_Q : Integrable (fun v : Vec3 => ang v ^ 2 * Qplus δ σ v) volume := by
    have h1 := hg1.integral_prod_left.integral_prod_left
    convert h1 using 1; ext v; unfold Qplus; rw [← integral_const_mul]
    congr 1; ext w; rw [← integral_const_mul]; congr 1; ext σ0
    simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]; ring
  have hI_l1 : Integrable (fun v : Vec3 => ang v ^ 2 * (δ v * nu σ v)) volume := by
    have h1 := hl1.integral_prod_left.integral_prod_left
    convert h1 using 1; ext v; unfold nu; simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]
    rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
  have hI_l2 : Integrable (fun v : Vec3 => ang v ^ 2 * (σ v * nu δ v)) volume := by
    have h1 := hl2.integral_prod_left.integral_prod_left
    convert h1 using 1; ext v; unfold nu; simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]
    rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
  have hstep1 : (∫ v, diffG a b v) ≤
      ∫ v : Vec3, ((ang v ^ 2 * Qplus δ σ v - (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) +
        (1 / 2 : ℝ) * (ang v ^ 2 * (σ v * nu δ v))) := by
    refine integral_mono_ae (integrable_diffG hp hM ham hbm ha0 hb0 ha hb)
      ((hI_Q.sub (hI_l1.const_mul _)).add (hI_l2.const_mul _)) ?_
    filter_upwards [sgn0_mul_Q_sub_le_ae hp hM ham hbm ha0 hb0 ha hb] with v hv
    have hmul := mul_le_mul_of_nonneg_left hv (sq_nonneg (ang v))
    unfold diffG
    linarith
  have hlin : (∫ v : Vec3, ((ang v ^ 2 * Qplus δ σ v - (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) +
        (1 / 2 : ℝ) * (ang v ^ 2 * (σ v * nu δ v)))) =
      (∫ v : Vec3, ang v ^ 2 * Qplus δ σ v) - (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (δ v * nu σ v)) +
        (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (σ v * nu δ v)) := by
    have h1 : Integrable (fun v : Vec3 => (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) volume :=
      hI_l1.const_mul (1 / 2 : ℝ)
    have h2 : Integrable (fun v : Vec3 => (1 / 2 : ℝ) * (ang v ^ 2 * (σ v * nu δ v))) volume :=
      hI_l2.const_mul (1 / 2 : ℝ)
    have hsub : Integrable (fun v : Vec3 => ang v ^ 2 * Qplus δ σ v -
        (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) volume := hI_Q.sub h1
    rw [integral_add hsub h2, integral_sub hI_Q h1, integral_const_mul, integral_const_mul]
  rw [hlin, integral_ang_sq_mul_Qplus hp h2M h2M hδ_m hσ_m hδ_nn hσ_nn hδ_bd hσ_bd] at hstep1
  have hstep2 := integral_ang_sq_mul_nu_le hp h2M h2M hσ_m hδ_m hσ_nn hδ_nn hσ_bd hδ_bd
  have hL_eq : 2 * (2 * M) * (∫ v : Vec3, ang v ^ (-(p - 3))) = lipC p M := by unfold lipC; ring
  rw [hL_eq] at hstep2
  refine le_trans ?_ hstep2
  linarith

lemma gronwall_of_le {T B L A : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hL : 0 ≤ L) (hA : 0 ≤ A) {E : ℝ → ℝ} (hE : Measurable E)
    (hbd : ∀ t ∈ Icc 0 T, 0 ≤ E t ∧ E t ≤ B) (h : ∀ t ∈ Icc 0 T, E t ≤ A + L * ∫ s in (0 : ℝ)..t, E s) :
    E T ≤ A * Real.exp (L * T) := by
  let D : ℝ → ℝ := fun t => max (E t - A * Real.exp (L * t)) 0
  have hD : Measurable D := (hE.sub (by fun_prop)).max measurable_const
  have hDbd : ∀ t ∈ Icc 0 T, 0 ≤ D t ∧ D t ≤ B := fun t ht =>
    ⟨le_max_right _ _, max_le (by linarith [(hbd t ht).2, mul_nonneg hA (Real.exp_pos (L * t)).le]) hB⟩
  have hint : ∀ (F : ℝ → ℝ), Measurable F → (∀ t ∈ Icc 0 T, 0 ≤ F t ∧ F t ≤ B) → ∀ t ∈ Icc 0 T,
      IntervalIntegrable F volume 0 t := by
    intro F hF hFb t ht
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono' hF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hb := hFb s ⟨hs.1, hs.2.trans ht.2⟩
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  have hexp : ∀ t : ℝ, L * (∫ s in (0 : ℝ)..t, A * Real.exp (L * s)) = A * Real.exp (L * t) - A := by
    intro t
    have hder : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => A * Real.exp (L * s)) (L * (A * Real.exp (L * s))) s := by
      intro s _
      have h1 := (((hasDerivAt_id' s).const_mul L).exp).const_mul A
      convert h1 using 1
      ring
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun s => L * (A * Real.exp (L * s))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at h2
    rw [h2]; simp
  have hz := gronwall_zero_of_le_integral hT hB hL hD hDbd (fun t ht => by
    have hDi := hint D hD hDbd t ht
    have hEi := hint E hE hbd t ht
    have hXi : IntervalIntegrable (fun s => A * Real.exp (L * s)) volume 0 t :=
      (by fun_prop : Continuous fun s => A * Real.exp (L * s)).intervalIntegrable _ _
    refine max_le ?_ (mul_nonneg hL (intervalIntegral.integral_nonneg ht.1 fun s _ => le_max_right _ _))
    have h1 : (∫ s in (0 : ℝ)..t, (E s - A * Real.exp (L * s))) ≤ ∫ s in (0 : ℝ)..t, D s :=
      intervalIntegral.integral_mono_on ht.1 (hEi.sub hXi) hDi fun s _ => le_max_left _ _
    rw [intervalIntegral.integral_sub hEi hXi] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hL
    rw [mul_sub, hexp] at h2
    linarith [h t ht]) T ⟨hT, le_rfl⟩
  have h3 : E T - A * Real.exp (L * T) ≤ D T := le_max_left _ _
  linarith

/-- Along almost every `v` the weighted distance of two solutions is the integral of its derivative. -/
lemma ae_diff_eq {p : ℝ} {f g : ℝ → Vec3 → ℝ} {f₀ g₀ : Vec3 → ℝ} (hf : VelSol p f f₀) (hg : VelSol p g g₀) {t : ℝ}
    (ht : 0 ≤ t) : ∀ᵐ v ∂volume, ang v ^ 2 * |f t v - g t v| =
      ang v ^ 2 * |f 0 v - g 0 v| + ∫ s in Icc (0 : ℝ) t, diffG (f s) (g s) v := by
  filter_upwards [hf.mild, hg.mild] with v hfm hgm
  have hq : IntervalIntegrable (fun s => Q (f s) v - Q (g s) v) volume 0 t := (hfm t ht).1.sub (hgm t ht).1
  let d : ℝ → ℝ := fun s => f s v - g s v
  have hdiff_ac : ∀ s ∈ Icc (0 : ℝ) t, d s = d 0 + ∫ τ in (0 : ℝ)..s, (Q (f τ) v - Q (g τ) v) := by
    intro s hs
    dsimp only [d]
    rw [(hfm s hs.1).2, (hgm s hs.1).2, intervalIntegral.integral_sub (hfm s hs.1).1 (hgm s hs.1).1]
    ring
  have hneg_ac : ∀ s ∈ Icc (0 : ℝ) t, (-d s) = (-d 0) + ∫ τ in (0 : ℝ)..s, -(Q (f τ) v - Q (g τ) v) := by
    intro s hs
    rw [hdiff_ac s hs, intervalIntegral.integral_neg]; ring
  obtain ⟨hp1_int, hp1⟩ := ac_pos_part_sub_eq_integral ht 0 hq hdiff_ac
  obtain ⟨hp2_int, hp2⟩ := ac_pos_part_sub_eq_integral (g := fun s => -d s) ht 0 hq.neg hneg_ac
  have habs : ∀ x : ℝ, |x| = max (x - 0) 0 + max (-x - 0) 0 := by
    intro x
    rcases le_total x 0 with hle | hge
    · rw [abs_of_nonpos hle, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg hge, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have habs_eq : |d t| = |d 0| + ∫ τ in (0 : ℝ)..t, sgn0 (d τ) * (Q (f τ) v - Q (g τ) v) := by
    have hsum : (∫ τ in (0 : ℝ)..t, sgn0 (d τ) * (Q (f τ) v - Q (g τ) v)) = |d t| - |d 0| := by
      rw [habs (d t), habs (d 0)]
      have hadd := congrArg₂ (· + ·) hp1 hp2
      rw [← intervalIntegral.integral_add hp1_int hp2_int] at hadd
      refine Eq.trans ?_ (hadd.symm.trans (by ring))
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [Pi.neg_apply, sgn0]; ring
    rw [hsum]; ring
  change ang v ^ 2 * |d t| = ang v ^ 2 * |d 0| + _
  rw [habs_eq, mul_add, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rfl

/-- **Stability:** the distance of two solutions in `L¹(⟨v⟩²)` grows at most exponentially. -/
theorem stability {p M T : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hT : 0 ≤ T) {f g : ℝ → Vec3 → ℝ} {f₀ g₀ : Vec3 → ℝ}
    (hf : VelSol p f f₀) (hg : VelSol p g g₀) (hfb : ∀ s ∈ Icc 0 T, weightedSupENNVel p (f s) ≤ ENNReal.ofReal M)
    (hgb : ∀ s ∈ Icc 0 T, weightedSupENNVel p (g s) ≤ ENNReal.ofReal M) :
    (∫ v, ang v ^ 2 * |f T v - g T v|) ≤ (∫ v, ang v ^ 2 * |f₀ v - g₀ v|) * Real.exp (lipC p M * T) := by
  have hfm := fun s => measurable_slice hf.meas s
  have hgm := fun s => measurable_slice hg.meas s
  let E : ℝ → ℝ := fun t => ∫ v, ang v ^ 2 * |f t v - g t v|
  have hE_meas : Measurable E := by
    have hm : Measurable (fun q : ℝ × Vec3 => ang q.2 ^ 2 * |f q.1 q.2 - g q.1 q.2|) :=
      ((measurable_ang.comp measurable_snd).pow_const 2).mul (continuous_abs.measurable.comp (hf.meas.sub hg.meas))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hdiff := fun s (hs : s ∈ Icc 0 T) =>
    integrable_sq_mul (by linarith : 5 < p) ((hfm s).sub (hgm s)) (ae_diff_bound hM (hfb s hs) (hgb s hs))
  have hE_nn : ∀ s, 0 ≤ E s := fun s => integral_nonneg fun v => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hE0 : E 0 = ∫ v, ang v ^ 2 * |f₀ v - g₀ v| := by
    refine integral_congr_ae ?_
    filter_upwards [hf.init, hg.init] with v h1 h2
    rw [h1, h2]
  have hL0 : 0 ≤ lipC p M := lipC_nonneg hM
  have hB0 : 0 ≤ 2 * M * tailC p := mul_nonneg (by linarith) (tailC_nonneg p)
  rw [← hE0]
  refine gronwall_of_le hT hB0 hL0 (hE_nn 0) hE_meas (fun s hs => ⟨hE_nn s, (hdiff s hs).2⟩) fun t ht => ?_
  let G : ℝ × Vec3 → ℝ := fun q => diffG (f q.1) (g q.1) q.2
  have hG_meas : Measurable G :=
    ((measurable_ang.comp measurable_snd).pow_const 2).mul ((measurable_sgn0.comp (hf.meas.sub hg.meas)).mul
      ((measurable_Q_param hf.meas).sub (measurable_Q_param hg.meas)))
  have hG_int : Integrable G ((volume.restrict (Icc (0 : ℝ) t)).prod volume) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [MeasureTheory.lintegral_prod _ hG_meas.eNorm.aemeasurable]
    have htot : (∫⁻ s in Icc (0 : ℝ) t, ∫⁻ v : Vec3, ‖G (s, v)‖ₑ) ≤ ∫⁻ _ in Icc (0 : ℝ) t, collC p M := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      exact lintegral_diffG_le hp hM (hfm s) (hgm s) (hf.nonneg s hs.1) (hg.nonneg s hs.1) (hfb s hsT) (hgb s hsT)
    refine htot.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (collC_lt_top hp) measure_Icc_lt_top
  have hE_eq : E t = E 0 + ∫ s in Icc (0 : ℝ) t, ∫ v : Vec3, G (s, v) := by
    calc E t = ∫ v, (ang v ^ 2 * |f 0 v - g 0 v| + ∫ s in Icc (0 : ℝ) t, G (s, v)) :=
          integral_congr_ae (ae_diff_eq hf hg ht.1)
      _ = E 0 + ∫ v, ∫ s in Icc (0 : ℝ) t, G (s, v) :=
          integral_add (hdiff 0 ⟨le_rfl, hT⟩).1 hG_int.integral_prod_right
      _ = _ := by rw [← integral_prod_symm _ hG_int, integral_prod _ hG_int]
  change E t ≤ _
  rw [hE_eq, intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_const_mul]
  refine add_le_add le_rfl ?_
  have hLE_int : IntegrableOn (fun s => lipC p M * E s) (Icc (0 : ℝ) t) volume := by
    refine (integrableOn_const (C := lipC p M * (2 * M * tailC p)) (hs := measure_Icc_lt_top.ne)).mono'
      (hE_meas.const_mul _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg hL0 (hE_nn s))]
    exact mul_le_mul_of_nonneg_left (hdiff s ⟨hs.1, hs.2.trans ht.2⟩).2 hL0
  refine integral_mono_ae hG_int.integral_prod_left hLE_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  exact integral_diffG_le hp hM (hfm s) (hgm s) (hf.nonneg s hs.1) (hg.nonneg s hs.1) (hfb s hsT) (hgb s hsT)

/-- Two solutions with the same datum agree. -/
theorem velSol_unique {p : ℝ} (hp : 6 < p) {f g : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (hf : VelSol p f g₀)
    (hg : VelSol p g g₀) {t : ℝ} (ht : 0 ≤ t) : f t =ᵐ[volume] g t := by
  obtain ⟨W₁, h₁, hW₁⟩ := hf.bounded t ht
  obtain ⟨W₂, h₂, hW₂⟩ := hg.bounded t ht
  have hM : 0 ≤ max W₁ W₂ := h₁.trans (le_max_left _ _)
  have hfb : ∀ s ∈ Icc 0 t, weightedSupENNVel p (f s) ≤ ENNReal.ofReal (max W₁ W₂) := fun s hs =>
    (hW₁ s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hgb : ∀ s ∈ Icc 0 t, weightedSupENNVel p (g s) ≤ ENNReal.ofReal (max W₁ W₂) := fun s hs =>
    (hW₂ s hs).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have h := stability hp hM ht hf hg hfb hgb
  simp only [sub_self, abs_zero, mul_zero, integral_zero, zero_mul] at h
  have hnn : ∀ v, 0 ≤ ang v ^ 2 * |f t v - g t v| := fun v => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hint := (integrable_sq_mul (by linarith : 5 < p) ((measurable_slice hf.meas t).sub (measurable_slice hg.meas t))
    (ae_diff_bound hM (hfb t ⟨ht, le_rfl⟩) (hgb t ⟨ht, le_rfl⟩))).1
  have h0 := (integral_eq_zero_iff_of_nonneg hnn hint).1 (le_antisymm h (integral_nonneg hnn))
  filter_upwards [h0] with v hv
  have hne : ang v ^ 2 ≠ 0 := (pow_pos (ang_pos v) 2).ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hne))

/-! ### One measurable function for a family of solutions -/

lemma continuous_ball_integral {f : Vec3 → ℝ} (hf : Integrable f) {r : ℝ} (hr : 0 < r) :
    Continuous (fun v : Vec3 => ∫ w in Metric.closedBall v r, f w) := by
  have h : (fun v : Vec3 => ∫ w in Metric.closedBall v r, f w) =
      fun v => ∫ w, (Metric.closedBall v r).indicator f w := by
    ext v; rw [integral_indicator Metric.isClosed_closedBall.measurableSet]
  rw [h, continuous_iff_continuousAt]
  intro v₀
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖f w‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun v => hf.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet
  · exact Eventually.of_forall fun v => Eventually.of_forall fun w => norm_indicator_le_norm_self _ _
  · have hs : ∀ᵐ w ∂(volume : Measure Vec3), w ∉ Metric.sphere v₀ r :=
      measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere_of_ne_zero volume v₀ hr.ne')
    filter_upwards [hs] with w hw
    have hc : ContinuousAt (fun v : Vec3 => dist w v) v₀ := (continuous_const.dist continuous_id).continuousAt
    have hne : dist w v₀ ≠ r := fun h => hw (Metric.mem_sphere.2 h)
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hc.eventually_lt continuousAt_const h] with v hv
      rw [indicator_of_mem (Metric.mem_closedBall.2 h.le), indicator_of_mem (Metric.mem_closedBall.2 hv.le)]
    · filter_upwards [continuousAt_const.eventually_lt hc h] with v hv
      rw [indicator_of_notMem (fun hm => absurd (Metric.mem_closedBall.1 hm) (not_le.2 h)),
        indicator_of_notMem (fun hm => absurd (Metric.mem_closedBall.1 hm) (not_le.2 hv))]

/-- A family of integrable functions whose integrals over balls are measurable has a version that is measurable in all
variables. -/
lemma exists_measurable_version {α : Type*} [MeasurableSpace α] {ψ : α → Vec3 → ℝ} (hψ : ∀ q, Integrable (ψ q))
    (hm : ∀ (v : Vec3) (r : ℝ), 0 < r → Measurable fun q => ∫ w in Metric.closedBall v r, ψ q w) :
    ∃ Φ : α → Vec3 → ℝ, Measurable (Function.uncurry Φ) ∧ ∀ q, Φ q =ᵐ[volume] ψ q := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n => by positivity
  let A : ℕ → α × Vec3 → ℝ := fun n q => ⨍ w in Metric.closedBall q.2 (r n), ψ q.1 w
  have hA : ∀ n, Measurable (A n) := by
    intro n
    have h1 : Measurable (Function.uncurry fun (v : Vec3) (q : α) => ∫ w in Metric.closedBall v (r n), ψ q w) :=
      measurable_uncurry_of_continuous_of_measurable (fun q => continuous_ball_integral (hψ q) (hr n))
        (fun v => hm v _ (hr n))
    have h2 : A n = fun q => ((volume : Measure Vec3).real (Metric.closedBall 0 (r n)))⁻¹ *
        ∫ w in Metric.closedBall q.2 (r n), ψ q.1 w := by
      ext q
      simp only [A]
      rw [setAverage_eq, Measure.addHaar_real_closedBall_center, smul_eq_mul]
    rw [h2]
    exact (h1.comp measurable_swap).const_mul _
  refine ⟨fun q v => limsup (fun n => A n (q, v)) atTop, Measurable.limsup hA, fun q => ?_⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume (hψ q).locallyIntegrable 1] with v hv
  have hlim : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => hr n⟩
  have h := hv (l := atTop) (fun _ : ℕ => v) r hlim
    (Eventually.of_forall fun n => Metric.mem_closedBall_self (by rw [one_mul]; exact (hr n).le))
  exact h.limsup_eq

lemma VelSol.congr {p : ℝ} (hp : 6 < p) {φ ψ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : VelSol p φ g₀)
    (hm : Measurable (Function.uncurry ψ)) (h0 : ∀ t ≥ 0, ∀ v, 0 ≤ ψ t v)
    (he : ∀ᵐ v ∂volume, ∀ t ≥ 0, ψ t v = φ t v) : VelSol p ψ g₀ := by
  have hs : ∀ t ≥ 0, ψ t =ᵐ[volume] φ t := fun t ht => he.mono fun v hv => hv t ht
  refine ⟨hm, h0, fun T hT => ?_, (hs 0 le_rfl).trans h.init, ?_⟩
  · obtain ⟨W, hW0, hW⟩ := h.bounded T hT
    refine ⟨W, hW0, fun t ht => norm_le_of_ae ?_⟩
    filter_upwards [ae_of_norm_le hW0 (hW t ht), hs t ht.1] with v h1 h2
    rwa [h2]
  · have hfin : ∀ s ≥ 0, weightedSupENNVel p (φ s) < ⊤ := fun s hs => by
      obtain ⟨W, _, hW⟩ := h.bounded s hs
      exact (hW s ⟨hs, le_rfl⟩).trans_lt ENNReal.ofReal_lt_top
    filter_upwards [h.mild, he, ae_Q_congr hp hm h.meas h0 h.nonneg hfin hs] with v h1 h2 h3 t ht
    have h4 : (fun s => Q (φ s) v) =ᵐ[volume.restrict (uIoc 0 t)] fun s => Q (ψ s) v := by
      refine ae_restrict_of_ae_restrict_of_subset (t := Ici 0) ?_ (h3.mono fun s hs => hs.symm)
      rw [uIoc_of_le ht]
      exact fun s hs => hs.1.le
    refine ⟨(h1 t ht).1.congr_ae h4, ?_⟩
    rw [h2 t ht, h2 0 le_rfl, (h1 t ht).2, intervalIntegral.integral_congr_ae_restrict h4]

/-- The correction on a null set: the equation holds for almost every `v` at all times. -/
lemma exists_good_version {α : Type*} [MeasurableSpace α] {p : ℝ} (hp : 6 < p) {F : α → Vec3 → ℝ}
    (hF : Measurable (Function.uncurry F)) {ψ : α → ℝ → Vec3 → ℝ} (hψ : ∀ x, VelSol p (ψ x) (F x))
    {Φ : ℝ × α → Vec3 → ℝ} (hΦ : Measurable (Function.uncurry Φ)) (h : ∀ x, ∀ t ≥ 0, Φ (t, x) =ᵐ[volume] ψ x t) :
    ∃ φ : ℝ → α → Vec3 → ℝ, Measurable (fun q : (ℝ × α) × Vec3 => φ q.1.1 q.1.2 q.2) ∧
      ∀ x, VelSol p (fun τ => φ τ x) (F x) := by
  let Φ₀ : ℝ × α → Vec3 → ℝ := fun q v => max (Φ q v) 0
  have hΦ₀ : Measurable (Function.uncurry Φ₀) := hΦ.max measurable_const
  have hQ : Measurable fun q : (ℝ × α) × Vec3 => Q (Φ₀ q.1) q.2 := measurable_Q_param hΦ₀
  let φ : ℝ → α → Vec3 → ℝ := fun τ x v => max (F x v + ∫ s in Icc 0 τ, Q (Φ₀ (s, x)) v) 0
  have hφ : Measurable (fun q : (ℝ × α) × Vec3 => φ q.1.1 q.1.2 q.2) := by
    refine Measurable.max (Measurable.add ?_ ?_) measurable_const
    · exact hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_setIntegral_Icc (a := fun _ : (ℝ × α) × Vec3 => (0 : ℝ)) (b := fun q => q.1.1)
        (F := fun q => Q (Φ₀ (q.2, q.1.1.2)) q.1.2) measurable_const (measurable_fst.comp measurable_fst)
        (hQ.comp ((measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
          (measurable_snd.comp measurable_fst)))
  refine ⟨φ, hφ, fun x => (hψ x).congr hp ?_ (fun t _ v => le_max_right _ _) ?_⟩
  · exact hφ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd :
      Measurable fun q : ℝ × Vec3 => ((q.1, x), q.2))
  · have hfin : ∀ s ≥ 0, weightedSupENNVel p (ψ x s) < ⊤ := fun s hs => by
      obtain ⟨W, _, hW⟩ := (hψ x).bounded s hs
      exact (hW s ⟨hs, le_rfl⟩).trans_lt ENNReal.ofReal_lt_top
    have hm : Measurable (Function.uncurry fun s => Φ₀ (s, x)) :=
      hΦ₀.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd :
        Measurable fun q : ℝ × Vec3 => ((q.1, x), q.2))
    have hs : ∀ s ≥ 0, Φ₀ (s, x) =ᵐ[volume] ψ x s := fun s hs => by
      filter_upwards [h x s hs] with v hv
      simp only [Φ₀]
      rw [hv, max_eq_left ((hψ x).nonneg s hs v)]
    filter_upwards [(hψ x).mild, (hψ x).init, ae_Q_congr hp hm (hψ x).meas (fun s _ v => le_max_right _ _)
      (hψ x).nonneg hfin hs] with v h1 h2 h3 t ht
    have h4 : (∫ s in Icc 0 t, Q (Φ₀ (s, x)) v) = ∫ s in (0 : ℝ)..t, Q (ψ x s) v := by
      rw [intervalIntegral.integral_of_le ht, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (t := Ici 0) (fun s hs => hs.1) h3)
    simp only [φ]
    rw [h4, ← h2, ← (h1 t ht).2, max_eq_left ((hψ x).nonneg t ht v)]

/-- The integrals over balls of the solutions are measurable in the time and the parameter. -/
lemma measurable_ball_integral {p : ℝ} (hp : 6 < p) {F : ℝ → Vec3 → ℝ} {ψ : ℝ → ℝ → Vec3 → ℝ}
    (hψ : ∀ x, VelSol p (ψ x) (F x)) {E : ℕ → Set ℝ} (hE : ∀ n, MeasurableSet (E n)) (hU : ∀ x, ∃ n, x ∈ E n)
    {W : ℕ → ℝ} (hW0 : ∀ n, 0 ≤ W n)
    (hW : ∀ n, ∀ x ∈ E n, ∀ t ≥ 0, weightedSupENNVel p (ψ x t) ≤ ENNReal.ofReal (W n))
    (hF : ∀ x, Tendsto (fun y => ∫ v, ang v ^ 2 * |F y v - F x v|) (𝓝 x) (𝓝 0)) (B : Set Vec3) :
    Measurable fun q : ℝ × ℝ => ∫ w in B, ψ q.2 (max q.1 0) w := by
  classical
  let J : ℝ × ℝ → ℝ := fun q => ∫ w in B, ψ q.2 (max q.1 0) w
  have hint : ∀ n, ∀ x ∈ E n, ∀ t ≥ 0, Integrable (ψ x t) := fun n x hx t ht =>
    integrable_of_ae_bound (by linarith : 5 < p) (measurable_slice (hψ x).meas t) (ae_of_norm_le (hW0 n) (hW n x hx t ht))
  have hu : ∀ n, Measurable (Function.uncurry fun (x : E n) (t : ℝ) => J (t, x.1)) := by
    intro n
    refine measurable_uncurry_of_continuous_of_measurable (fun t => ?_) (fun x => ?_)
    · rw [continuous_iff_continuousAt]
      intro x
      have ht : (0 : ℝ) ≤ max t 0 := le_max_right _ _
      have hle : ∀ y : E n, |J (t, y.1) - J (t, x.1)| ≤
          (∫ v, ang v ^ 2 * |F y.1 v - F x.1 v|) * Real.exp (lipC p (W n) * max t 0) := by
        intro y
        refine le_trans ?_ (stability hp (hW0 n) ht (hψ y.1) (hψ x.1) (fun s hs => hW n y.1 y.2 s hs.1)
          (fun s hs => hW n x.1 x.2 s hs.1))
        have hy := hint n y.1 y.2 _ ht
        have hx := hint n x.1 x.2 _ ht
        have hI := (integrable_sq_mul (by linarith : 5 < p)
          ((measurable_slice (hψ y.1).meas (max t 0)).sub (measurable_slice (hψ x.1).meas (max t 0)))
          (ae_diff_bound (hW0 n) (hW n y.1 y.2 _ ht) (hW n x.1 x.2 _ ht))).1
        calc |J (t, y.1) - J (t, x.1)| = |∫ w in B, (ψ y.1 (max t 0) w - ψ x.1 (max t 0) w)| := by
              rw [integral_sub hy.integrableOn hx.integrableOn]
          _ ≤ ∫ w in B, |ψ y.1 (max t 0) w - ψ x.1 (max t 0) w| := abs_integral_le_integral_abs
          _ ≤ ∫ w, |ψ y.1 (max t 0) w - ψ x.1 (max t 0) w| :=
              setIntegral_le_integral (hy.sub hx).abs (Eventually.of_forall fun w => abs_nonneg _)
          _ ≤ _ := integral_mono (hy.sub hx).abs hI fun w =>
              le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (one_le_ang w))
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun y => norm_nonneg _) hle ?_)
      have h1 := ((hF x.1).comp (continuous_subtypeVal.tendsto x)).mul_const (Real.exp (lipC p (W n) * max t 0))
      rw [zero_mul] at h1
      exact h1
    · have h1 : Measurable (Function.uncurry fun (t : ℝ) (w : Vec3) => ψ x.1 (max t 0) w) :=
        (hψ x.1).meas.comp (((measurable_fst.max measurable_const).prodMk measurable_snd) :
          Measurable fun q : ℝ × Vec3 => (max q.1 0, q.2))
      exact (h1.stronglyMeasurable.integral_prod_right (ν := volume.restrict B)).measurable
  let S : ℕ → Set (ℝ × ℝ) := fun n => {q | q.2 ∈ E n}
  have hS : ∀ n, MeasurableSet (S n) := fun n => measurable_snd (hE n)
  let Jn : ℕ → ℝ × ℝ → ℝ := fun n q => if hq : q ∈ S n then J q else 0
  have hJn : ∀ n, Measurable (Jn n) := fun n =>
    Measurable.dite (s := S n) (f := fun q => J q.1) (g := fun _ => 0)
      ((hu n).comp ((Measurable.subtype_mk (measurable_snd.comp measurable_subtypeVal) (h := fun q => q.2)).prodMk
        (measurable_fst.comp measurable_subtypeVal))) measurable_const (hS n)
  have hfind := Measurable.find hJn hS (fun q => hU q.2)
  have heq : J = fun q => Jn (Nat.find (hU q.2)) q := by
    ext q
    have hq : q ∈ S (Nat.find (hU q.2)) := Nat.find_spec (hU q.2)
    simp only [Jn]
    rw [dite_eq_left hq]
  change Measurable J
  rw [heq]
  exact hfind

/-! ### Data far from local equilibrium -/

/-- The data `F(x, ·)` depend continuously on `x` in `L¹(⟨v⟩²)`. -/
lemma tendsto_datum {p L₀ : ℝ} (hp : 6 < p) {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) (x : ℝ) :
    Tendsto (fun y => ∫ v, ang v ^ 2 * |F y v - F x v|) (𝓝 x) (𝓝 0) := by
  obtain ⟨D, hD0, hDm, hDfin, hD⟩ := hF.smooth
  have hFm : ∀ y, Measurable (F y) := measurable_slice hF.meas
  have h1 := hD 0 x
  rw [hD0] at h1
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ weightedSupENNVel p (D 1 x) ≤ ENNReal.ofReal K :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (hDfin 1 x).ne).ge⟩
  have hev : ∀ᶠ r : ℝ in 𝓝[≠] 0, (∫ v, ang v ^ 2 * |F (x + r) v - F x v|) ≤ |r| * ((1 + K) * tailC p) := by
    have h2 := h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
    filter_upwards [h2, self_mem_nhdsWithin] with r hr hr0
    have hr0 : r ≠ 0 := hr0
    have h3 : weightedSupENNVel p (fun v => (F (x + r) v - F x v) / r - D (0 + 1) x v) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]; exact hr.le
    have hae : ∀ᵐ v ∂volume, ang v ^ p * |F (x + r) v - F x v| ≤ |r| * (1 + K) := by
      filter_upwards [ae_of_norm_le zero_le_one h3, ae_of_norm_le hK0 hK] with v h4 h5
      have hA : 0 ≤ ang v ^ p := Real.rpow_nonneg (ang_pos v).le p
      have h6 : |F (x + r) v - F x v| ≤ |r| * (|(F (x + r) v - F x v) / r - D 1 x v| + |D 1 x v|) := by
        have h7 : F (x + r) v - F x v = r * (((F (x + r) v - F x v) / r - D 1 x v) + D 1 x v) := by
          field_simp; ring
        calc |F (x + r) v - F x v| = |r| * |((F (x + r) v - F x v) / r - D 1 x v) + D 1 x v| := by
              rw [← abs_mul, ← h7]
          _ ≤ _ := mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      calc ang v ^ p * |F (x + r) v - F x v|
          ≤ ang v ^ p * (|r| * (|(F (x + r) v - F x v) / r - D 1 x v| + |D 1 x v|)) :=
            mul_le_mul_of_nonneg_left h6 hA
        _ = |r| * (ang v ^ p * |(F (x + r) v - F x v) / r - D 1 x v| + ang v ^ p * |D 1 x v|) := by ring
        _ ≤ |r| * (1 + K) := mul_le_mul_of_nonneg_left (add_le_add h4 h5) (abs_nonneg _)
    refine ((integrable_sq_mul (by linarith : 5 < p) ((hFm (x + r)).sub (hFm x)) hae).2).trans_eq ?_
    ring
  have hev' : ∀ᶠ r : ℝ in 𝓝 0, (∫ v, ang v ^ 2 * |F (x + r) v - F x v|) ≤ |r| * ((1 + K) * tailC p) := by
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with r hr
    by_cases h0 : r = 0
    · subst h0; simp
    · exact hr h0
  have hlim : Tendsto (fun r : ℝ => ∫ v, ang v ^ 2 * |F (x + r) v - F x v|) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun r => integral_nonneg fun v =>
      mul_nonneg (sq_nonneg _) (abs_nonneg _)) hev' ?_
    have h8 : Tendsto (fun r : ℝ => |r| * ((1 + K) * tailC p)) (𝓝 0) (𝓝 (|0| * ((1 + K) * tailC p))) :=
      (continuous_abs.tendsto 0).mul_const _
    rwa [abs_zero, zero_mul] at h8
  have hsub : Tendsto (fun y : ℝ => y - x) (𝓝 x) (𝓝 0) := by
    have h9 : Tendsto (fun y : ℝ => y - x) (𝓝 x) (𝓝 (x - x)) := (continuous_id.sub continuous_const).tendsto x
    rwa [sub_self] at h9
  refine (hlim.comp hsub).congr fun y => ?_
  simp only [Function.comp_apply, add_sub_cancel]

/-- The points where the datum has a norm of at most `n + 1` and a state in the box with the bounds `1 / (n + 1)` and `n + 1`. -/
def goodSet (p : ℝ) (F : ℝ → Vec3 → ℝ) (n : ℕ) : Set ℝ :=
  {x | (∀ᵐ v ∂(volume : Measure Vec3), ang v ^ p * |F x v| ≤ (n : ℝ) + 1) ∧
    (gasState (F x)).InBox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)}

lemma measurableSet_goodSet {p : ℝ} {F : ℝ → Vec3 → ℝ} (hF : Measurable (Function.uncurry F)) (n : ℕ) :
    MeasurableSet (goodSet p F n) := by
  have hdens : Measurable fun x => dens (F x) := (hF.stronglyMeasurable.integral_prod_right).measurable
  have hv0 : Measurable fun v : Vec3 => v 0 := by fun_prop
  have hflux : Measurable fun x => massFlux (F x) := by
    have h1 : Measurable (Function.uncurry fun (x : ℝ) (v : Vec3) => v 0 * F x v) := (hv0.comp measurable_snd).mul hF
    exact (h1.stronglyMeasurable.integral_prod_right).measurable
  have hvelU : Measurable fun x => velU (F x) := hflux.div hdens
  have hmean : Measurable fun x => meanV (F x) := by
    have h1 : Measurable (Function.uncurry fun (x : ℝ) (v : Vec3) => F x v • v) := hF.smul measurable_snd
    exact hdens.inv.smul (h1.stronglyMeasurable.integral_prod_right).measurable
  have htemp : Measurable fun x => tempV (F x) := by
    have h1 : Measurable (Function.uncurry fun (x : ℝ) (v : Vec3) => ‖v - meanV (F x)‖ ^ 2 * F x v) :=
      (((measurable_snd.sub (hmean.comp measurable_fst)).norm).pow_const 2).mul hF
    exact ((hdens.const_mul 3).inv).mul (h1.stronglyMeasurable.integral_prod_right).measurable
  have hset : MeasurableSet {q : ℝ × Vec3 | ¬ ang q.2 ^ p * |F q.1 q.2| ≤ (n : ℝ) + 1} :=
    (measurableSet_le (((measurable_ang.comp measurable_snd).pow_const p).mul (continuous_abs.measurable.comp hF))
      measurable_const).compl
  have h1 : MeasurableSet {x | ∀ᵐ v ∂(volume : Measure Vec3), ang v ^ p * |F x v| ≤ (n : ℝ) + 1} :=
    (measurable_measure_prodMk_left (ν := (volume : Measure Vec3)) hset) (measurableSet_singleton 0)
  have h2 : MeasurableSet {x | 1 / ((n : ℝ) + 1) ≤ dens (F x) ∧ dens (F x) ≤ (n : ℝ) + 1 ∧
      |velU (F x)| ≤ (n : ℝ) + 1 ∧ 1 / ((n : ℝ) + 1) ≤ tempV (F x) ∧ tempV (F x) ≤ (n : ℝ) + 1} :=
    (measurableSet_le measurable_const hdens).inter ((measurableSet_le hdens measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp hvelU) measurable_const).inter
        ((measurableSet_le measurable_const htemp).inter (measurableSet_le htemp measurable_const))))
  exact h1.inter h2

lemma exists_goodSet {p L₀ : ℝ} {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) (x : ℝ) : ∃ n, x ∈ goodSet p F n := by
  obtain ⟨D, hD0, _, hDfin, _⟩ := hF.smooth
  have hfin : weightedSupENNVel p (F x) < ⊤ := by have h := hDfin 0 x; rwa [hD0] at h
  obtain ⟨hρ, hθ⟩ := hF.pos x
  let N : ℝ := (weightedSupENNVel p (F x)).toReal + dens (F x) + (dens (F x))⁻¹ + |velU (F x)| + tempV (F x) +
    (tempV (F x))⁻¹
  obtain ⟨n, hn⟩ := exists_nat_ge N
  have h0 : 0 ≤ (weightedSupENNVel p (F x)).toReal := ENNReal.toReal_nonneg
  have h1 := inv_pos.2 hρ
  have h2 := inv_pos.2 hθ
  have h3 := abs_nonneg (velU (F x))
  simp only [N] at hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_of_norm_le h0 (ENNReal.ofReal_toReal hfin.ne).ge] with v hv
    linarith
  · change 1 / ((n : ℝ) + 1) ≤ dens (F x)
    rw [one_div]; exact inv_le_of_inv_le₀ hρ (by linarith)
  · change dens (F x) ≤ _
    linarith
  · change |velU (F x)| ≤ _
    linarith
  · change 1 / ((n : ℝ) + 1) ≤ tempV (F x)
    rw [one_div]; exact inv_le_of_inv_le₀ hθ (by linarith)
  · change tempV (F x) ≤ _
    linarith

/-- A solution that stays near its state is bounded in the norm by the norm of the datum. -/
lemma norm_le_of_relax {p C P : ℝ} (hC : 0 ≤ C) {φ : ℝ → Vec3 → ℝ} {g₀ M : Vec3 → ℝ} (h : VelSol p φ g₀)
    (hg : ∀ᵐ v ∂volume, ang v ^ p * |g₀ v| ≤ P)
    (hr : ∀ t ≥ 0, weightedSupENNVel p (fun v => φ t v - M v) ≤ ENNReal.ofReal C) {t : ℝ} (ht : 0 ≤ t) :
    weightedSupENNVel p (φ t) ≤ ENNReal.ofReal (2 * C + P) := by
  refine norm_le_of_ae ?_
  filter_upwards [ae_of_norm_le hC (hr t ht), ae_of_norm_le hC (hr 0 le_rfl), h.init, hg] with v h1 h2 h3 h4
  rw [h3] at h2
  have hA : 0 ≤ ang v ^ p := Real.rpow_nonneg (ang_pos v).le p
  have h5 : |φ t v| ≤ |φ t v - M v| + |g₀ v - M v| + |g₀ v| := by
    calc |φ t v| = |(φ t v - M v) - (g₀ v - M v) + g₀ v| := by congr 1; ring
      _ ≤ |(φ t v - M v) - (g₀ v - M v)| + |g₀ v| := abs_add_le _ _
      _ ≤ _ := by linarith [abs_sub (φ t v - M v) (g₀ v - M v)]
  have h6 := mul_le_mul_of_nonneg_left h5 hA
  rw [mul_add, mul_add] at h6
  linarith

end GasFollowsEuler.Profile
