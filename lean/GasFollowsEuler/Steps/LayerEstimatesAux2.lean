-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux1

public import GasFollowsEuler.Steps.LinStability

public import GasFollowsEuler.Steps.Homogeneous

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.Restart

@[expose] public section

/-! # Tools for the initial layer, 2: comparison of two solutions and continuation -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma nu_meas {g : ℝ → Phase → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun q : ℝ × Phase => nu (fun w => g q.1 (q.2.1, w)) q.2.2) := by
  unfold nu
  have hm : Measurable (fun p : (ℝ × Phase) × Vec3 => ‖p.1.2.2 - p.2‖ * g p.1.1 (p.1.2.1, p.2)) :=
    ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd).norm.mul
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

lemma Qplus_meas {g h : ℝ → Phase → ℝ} (hg : Measurable (Function.uncurry g)) (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Phase => Qplus (fun w => g q.1 (q.2.1, w)) (fun w => h q.1 (q.2.1, w)) q.2.2) := by
  unfold Qplus
  let v_of : ((ℝ × Phase) × Vec3) × Sphere2 → Vec3 := fun p => p.1.1.2.2
  let w_of : ((ℝ × Phase) × Vec3) × Sphere2 → Vec3 := fun p => p.1.2
  let s_of : ((ℝ × Phase) × Vec3) × Sphere2 → Vec3 := fun p => p.2.1
  have hv : Measurable v_of := measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hw : Measurable w_of := measurable_snd.comp measurable_fst
  have hs : Measurable s_of := continuous_subtypeVal.measurable.comp measurable_snd
  have hvpost : Measurable (fun p => vPost (v_of p) (w_of p) (s_of p)) := by
    unfold vPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).add (((hv.sub hw).norm.div_const 2).smul hs)
  have hwpost : Measurable (fun p => wPost (v_of p) (w_of p) (s_of p)) := by
    unfold wPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).sub (((hv.sub hw).norm.div_const 2).smul hs)
  have ht : Measurable (fun p : ((ℝ × Phase) × Vec3) × Sphere2 => p.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hx : Measurable (fun p : ((ℝ × Phase) × Vec3) × Sphere2 => p.1.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hm1 : Measurable (fun p : ((ℝ × Phase) × Vec3) × Sphere2 =>
      ‖v_of p - w_of p‖ * (g p.1.1.1 (p.1.1.2.1, vPost (v_of p) (w_of p) (s_of p)) *
         h p.1.1.1 (p.1.1.2.1, wPost (v_of p) (w_of p) (s_of p)))) :=
    (hv.sub hw).norm.mul ((hg.comp (ht.prodMk (hx.prodMk hvpost))).mul
      (hh.comp (ht.prodMk (hx.prodMk hwpost))))
  exact hm1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable

lemma QQ_meas {G g : ℝ → Phase → ℝ} (hG : Measurable (Function.uncurry G)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun q : ℝ × Phase => QQ (G q.1) (g q.1) q.2) := by
  unfold QQ Qbilin
  exact ((((Qplus_meas hG hg).add (Qplus_meas hg hG)).sub (hG.mul (nu_meas hg))).sub
    (hg.mul (nu_meas hG))).const_mul _

lemma cur {g : ℝ → Phase → ℝ} (hg : Measurable (Function.uncurry g)) (t : ℝ) : Measurable (g t) :=
  hg.comp (measurable_const.prodMk measurable_id)

lemma cst {g : Phase → ℝ} (hg : Measurable g) : Measurable (Function.uncurry fun _ : ℝ => g) :=
  hg.comp measurable_snd

lemma slc {g : Phase → ℝ} (hg : Measurable g) (x : ℝ) : Measurable (fun v => g (x, v)) :=
  hg.comp (measurable_const.prodMk measurable_id)

lemma QQ_meas1 {G g : Phase → ℝ} (hG : Measurable G) (hg : Measurable g) : Measurable (QQ G g) := by
  have h := QQ_meas (G := fun _ => G) (g := fun _ => g) (cst hG) (cst hg)
  have h2 : Measurable (fun z : Phase => ((0 : ℝ), z)) := measurable_const.prodMk measurable_id
  have h3 : QQ G g = (fun q : ℝ × Phase => QQ G g q.2) ∘ (fun z : Phase => ((0 : ℝ), z)) := by
    ext z; simp only [Function.comp_apply]
  rw [h3]
  exact h.comp h2

/-! ### Bilinearity almost everywhere on the phase space -/

lemma QQ_slice (g h : Phase → ℝ) (x : ℝ) (v : Vec3) :
    QQ g h (x, v) = Qbilin (fun w => g (x, w)) (fun w => h (x, w)) v := rfl

lemma QQ_le {p CQ A B : ℝ} (hC : QConst p CQ) {g h : Phase → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hgb : PB p A g) (hhb : PB p B h) :
    ∀ᵐ z : Phase, |QQ g h z| ≤ CQ * A * B * (ang z.2 * ang z.2 ^ (-p)) := by
  have hm : MeasurableSet {z : Phase | |QQ g h z| ≤ CQ * A * B * (ang z.2 * ang z.2 ^ (-p))} := by
    have h1 : Measurable (fun z : Phase => CQ * A * B * (ang z.2 * ang z.2 ^ (-p))) :=
      ((measurable_ang.mul (tp_meas p)).comp measurable_snd).const_mul _
    exact measurableSet_le (mabs (QQ_meas1 hg hh)) h1
  refine ae_of_slice hm ?_
  filter_upwards [hgb.slice, hhb.slice] with x h1 h2
  have h3 := hC.2 A B (fun v => g (x, v)) (fun v => h (x, v)) (slc hg x) (slc hh x) h1 h2
  filter_upwards [h3] with v hv
  rw [QQ_slice]; exact hv

lemma QQ_sub_left {p A B C : ℝ} (hp : 6 < p) {g g' h : Phase → ℝ} (hg : Measurable g) (hg' : Measurable g')
    (hh : Measurable h) (hgb : PB p A g) (hgb' : PB p B g') (hhb : PB p C h) :
    QQ (fun w => g w - g' w) h =ᵐ[volume] fun z => QQ g h z - QQ g' h z := by
  have hd : Measurable (fun w => g w - g' w) := hg.sub hg'
  have hm : MeasurableSet {z : Phase | QQ (fun w => g w - g' w) h z = QQ g h z - QQ g' h z} :=
    measurableSet_eq_fun (QQ_meas1 hd hh) ((QQ_meas1 hg hh).sub (QQ_meas1 hg' hh))
  refine ae_of_slice hm ?_
  filter_upwards [hgb.slice, hgb'.slice, hhb.slice] with x h1 h2 h3
  have h4 := Qbilin_sub_left hp (slc hg x) (slc hg' x) (slc hh x) h1 h2 h3
  filter_upwards [h4] with v hv
  rw [QQ_slice, QQ_slice, QQ_slice]; exact hv

lemma QQ_sub_right {p A B C : ℝ} (hp : 6 < p) {g g' h : Phase → ℝ} (hg : Measurable g) (hg' : Measurable g')
    (hh : Measurable h) (hgb : PB p A g) (hgb' : PB p B g') (hhb : PB p C h) :
    QQ h (fun w => g w - g' w) =ᵐ[volume] fun z => QQ h g z - QQ h g' z := by
  rw [QQ_symm h, QQ_symm h g, QQ_symm h g']
  exact QQ_sub_left hp hg hg' hh hgb hgb' hhb

lemma QQ_smul_left (c : ℝ) (g h : Phase → ℝ) (z : Phase) : QQ (fun w => c * g w) h z = c * QQ g h z :=
  Qbilin_smul_left c _ _ _

lemma QQ_add_left {p A B C : ℝ} (hp : 6 < p) {g g' h : Phase → ℝ} (hg : Measurable g) (hg' : Measurable g')
    (hh : Measurable h) (hgb : PB p A g) (hgb' : PB p B g') (hhb : PB p C h) :
    QQ (fun w => g w + g' w) h =ᵐ[volume] fun z => QQ g h z + QQ g' h z := by
  have h1 := QQ_sub_left hp hg (hg'.const_mul (-1)) hh hgb (hgb'.smul (-1)) hhb
  filter_upwards [h1] with z hz
  rw [QQ_smul_left] at hz
  have e : (fun w => g w + g' w) = fun w => g w - -1 * g' w := by ext w; ring
  rw [e, hz]; ring

/-- `Q(u, u) - Q(w, w) = 2 Q((u + w)/2, u - w)`. -/
lemma QQ_diff {p A B : ℝ} (hp : 6 < p) {u w : Phase → ℝ} (hu : Measurable u) (hw : Measurable w)
    (hub : PB p A u) (hwb : PB p B w) :
    (fun z => QQ u u z - QQ w w z) =ᵐ[volume] fun z => 2 * QQ (fun y => 2⁻¹ * (u y + w y)) (fun y => u y - w y) z := by
  have hd : Measurable (fun y => u y - w y) := hu.sub hw
  filter_upwards [QQ_add_left hp hu hw hd hub hwb (hub.sub hwb), QQ_sub_right hp hu hw hu hub hwb hub,
    QQ_sub_right hp hu hw hw hub hwb hwb] with z h1 h2 h3
  rw [QQ_smul_left, h1, h2, h3, QQ_symm w u]; ring

/-! ### Mild derivatives -/

/-- `R` is the derivative of `u` along almost every free path. -/
def MildD (a b : ℝ) (u R : ℝ → Phase → ℝ) : Prop :=
  ∀ᵐ z : Phase, ∀ t ∈ Icc a b, IntervalIntegrable (fun s => R s (z.1 + (s - a) * z.2 0, z.2)) volume a t ∧
    u t (z.1 + (t - a) * z.2 0, z.2) = u a z + ∫ s in a..t, R s (z.1 + (s - a) * z.2 0, z.2)

lemma MildD.sub {a b : ℝ} {u R u' R' : ℝ → Phase → ℝ} (h : MildD a b u R) (h' : MildD a b u' R') :
    MildD a b (fun t z => u t z - u' t z) (fun t z => R t z - R' t z) := by
  filter_upwards [h, h'] with z h1 h2 t ht
  obtain ⟨i1, e1⟩ := h1 t ht
  obtain ⟨i2, e2⟩ := h2 t ht
  refine ⟨i1.sub i2, ?_⟩
  rw [e1, e2, intervalIntegral.integral_sub i1 i2]; ring

lemma MildD.trans {a b : ℝ} {u R : ℝ → Phase → ℝ} (h : MildD a b u R) (r : ℝ) :
    MildD a b (fun t z => u t (z.1 + r, z.2)) (fun t z => R t (z.1 + r, z.2)) := by
  have h1 := ae_trans h r
  filter_upwards [h1] with z hz t ht
  have h2 := hz t ht
  have e : ∀ s, z.1 + r + (s - a) * z.2 0 = z.1 + (s - a) * z.2 0 + r := fun s => by ring
  simp only [e] at h2
  exact h2

lemma MildD.congr {a b : ℝ} {u R R' : ℝ → Phase → ℝ} (h : MildD a b u R) (hR : Measurable (Function.uncurry R))
    (hR' : Measurable (Function.uncurry R')) (he : ∀ s ∈ Icc a b, R s =ᵐ[volume] R' s) : MildD a b u R' := by
  have h1 := ae_path (a := a) (b := b) (fun q => Function.uncurry R q = Function.uncurry R' q)
    (measurableSet_eq_fun hR hR') (fun s hs => he s hs)
  filter_upwards [h, h1] with z hz h2 t ht
  obtain ⟨i1, e1⟩ := hz t ht
  have h3 : ∀ᵐ s ∂(volume.restrict (Icc a t)), R s (z.1 + (s - a) * z.2 0, z.2) = R' s (z.1 + (s - a) * z.2 0, z.2) :=
    ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) h2
  have h4 : (fun s => R s (z.1 + (s - a) * z.2 0, z.2)) =ᵐ[volume.restrict (Ioc a t)]
      fun s => R' s (z.1 + (s - a) * z.2 0, z.2) := by
    exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) h3
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at i1 ⊢
    exact i1.congr h4
  · rw [e1, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    congr 1
    exact integral_congr_ae h4

lemma sol_mildD {p a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (h : IsSolution 1 p a (Icc a b) f f₀) :
    MildD a b f (fun s => QQ (f s) (f s)) := by
  filter_upwards [h.mild] with z hz t ht
  obtain ⟨i1, e1⟩ := hz t ht
  simp only [Q_eq_bilin] at i1 e1
  rw [inv_one, one_mul] at e1
  exact ⟨i1, e1⟩

/-! ### The weights -/

/-- The conditions for a weight in `x`. -/
def OmOK (ℓ : ℝ) (ω : ℝ → ℝ) : Prop := (∀ x, 0 < ω x ∧ ω x ≤ 1) ∧ ∀ x x', ω x ≤ ω x' * Real.exp (|x - x'| / ℓ)

/-- The weight `(1 + |x - y|/ℓ)⁻¹`. -/
noncomputable def om (ℓ y x : ℝ) : ℝ := (1 + |x - y| / ℓ)⁻¹

lemma om_ok {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (y : ℝ) : OmOK ℓ (om ℓ y) := by
  have h0 : 0 < ℓ := by linarith
  have h1 : ∀ x : ℝ, 0 ≤ |x| / ℓ := fun x => by positivity
  refine ⟨fun x => ⟨?_, ?_⟩, fun x x' => ?_⟩
  · have := h1 (x - y); unfold om; positivity
  · have := h1 (x - y); unfold om; exact inv_le_one_of_one_le₀ (by linarith)
  · unfold om
    have h2 := h1 (x - y)
    have h3 := h1 (x' - y)
    have h4 := h1 (x - x')
    have h5 := Real.add_one_le_exp (|x - x'| / ℓ)
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    have h6 : |x' - y| / ℓ ≤ |x - y| / ℓ + |x - x'| / ℓ := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ h0.le
      have := abs_sub_le x' x y
      rw [abs_sub_comm x' x] at this; linarith
    nlinarith [mul_nonneg h2 h4, Real.exp_pos (|x - x'| / ℓ)]

lemma om_near {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {y x : ℝ} (h : |x - y| ≤ 1) : 1 / 2 ≤ om ℓ y x := by
  unfold om
  have h0 : 0 < ℓ := by linarith
  have h1 : |x - y| / ℓ ≤ 1 := by rw [div_le_one h0]; linarith
  rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)

lemma om_mul {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (y x : ℝ) : om ℓ y x * (1 + |x - y|) ≤ ℓ := by
  unfold om
  have h0 : 0 < ℓ := by linarith
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ h0.ne']
  linarith

lemma one_ok (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : OmOK ℓ (fun _ => 1) :=
  ⟨fun _ => ⟨one_pos, le_rfl⟩, fun x x' => by
    rw [one_mul]; exact Real.one_le_exp (by positivity)⟩

/-! ### Linear stability in a convenient form -/

/-- The conclusion of `linear_stability` for solutions bounded by `W` with a collision frequency at least `ν ⟨v⟩`. -/
def LSConst (p W ν ℓ CS : ℝ) : Prop := 1 ≤ ℓ ∧ 1 ≤ CS ∧
  ∀ (a b : ℝ) (G g q : ℝ → Phase → ℝ) (ω : ℝ → ℝ), a ≤ b →
    Measurable (Function.uncurry G) → Measurable (Function.uncurry g) → Measurable (Function.uncurry q) →
    (∀ t ∈ Icc a b, ∀ z, 0 ≤ G t z) → (∀ t ∈ Icc a b, PB p W (G t)) →
    (∀ t ∈ Icc a b, ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => G t (x, w)) v) → OmOK ℓ ω →
    (∃ M : ℝ, ∀ t ∈ Icc a b, PB p M (g t)) → MildD a b g (fun s z => 2 * QQ (G s) (g s) z + q s z) →
      ∀ t ∈ Icc a b, ∀ A D : ℝ, 0 ≤ D → PB p A (fun z => ω z.1 * g a z) →
        (∀ s ∈ Icc a t, ∀ᵐ z : Phase, |ω z.1 * q s z| ≤ D * (ang z.2 * ang z.2 ^ (-p))) →
          PB p (CS * Real.exp (CS * (t - a)) * (A + D)) (fun z => ω z.1 * g t z)

lemma exists_LS (H : CitedInputs) {p W ν : ℝ} (hp : 6 < p) (hW : 0 < W) (hν : 0 < ν) :
    ∃ ℓ CS : ℝ, LSConst p W ν ℓ CS := by
  obtain ⟨ℓ, hℓ, CS, hCS, h⟩ := linear_stability hp hW hν H
  refine ⟨ℓ, CS, hℓ, hCS, ?_⟩
  intro a b G g q ω hab hG hg hq hG0 hGb hGν hω hgb hmild t ht A D hD hA hqb
  have hA0 := hA.nonneg
  let G' : ℝ → Phase → ℝ := fun t z => |G t z|
  have hG' : Measurable (Function.uncurry G') := mabs hG
  have hGG : ∀ t ∈ Icc a b, G' t = G t := fun t ht => by ext z; exact abs_of_nonneg (hG0 t ht z)
  have hmild' : MildD a b g (fun s z => 2 * QQ (G' s) (g s) z + q s z) := by
    refine hmild.congr (((QQ_meas hG hg).const_mul 2).add hq) (((QQ_meas hG' hg).const_mul 2).add hq) ?_
    intro s hs
    rw [hGG s hs]
  have hR := h a b G' g q ω hab hG' hg hq (fun t z => abs_nonneg _)
    (fun t ht => by rw [hGG t ht]; exact (pb_iff hW.le).mpr (hGb t ht))
    (fun t ht => by rw [hGG t ht]; exact hGν t ht) hω.1 hω.2 ?_ hmild' t ht A D hA0 hD ((pb_iff hA0).mpr hA) ?_
  · exact (pb_iff (by positivity)).mp hR
  · obtain ⟨M, hM⟩ := hgb
    exact ⟨M, fun t ht => (pb_iff (hM t ht).nonneg).mpr (hM t ht)⟩
  · intro s hs
    refine (pb_iff hD).mpr ?_
    filter_upwards [hqb s hs] with z hz
    have hp0 := ang_pos z.2
    rw [mul_right_comm, abs_mul, abs_of_pos (inv_pos.mpr hp0), ← div_eq_mul_inv, div_le_iff₀ hp0]
    linarith

lemma LSConst.nonneg {p W ν ℓ CS : ℝ} (h : LSConst p W ν ℓ CS) : 0 < ℓ ∧ 0 < CS := ⟨by linarith [h.1], by linarith [h.2.1]⟩

/-- Two solutions, compared with a weight. -/
lemma cmp {p W ν ℓ CS : ℝ} (hp : 6 < p) (hν : 0 < ν) (hLS : LSConst p W (ν / 2) ℓ CS) {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → Phase → ℝ} {f₀ g₀ : Phase → ℝ} {ω : ℝ → ℝ}
    (hf : IsSolution 1 p a (Icc a b) f f₀) (hg : IsSolution 1 p a (Icc a b) g g₀)
    (hfb : ∀ t ∈ Icc a b, PB p W (f t)) (hgb : ∀ t ∈ Icc a b, PB p W (g t))
    (hgν : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => g t (x, w)) v) (hω : OmOK ℓ ω)
    {A : ℝ} (hA : PB p A (fun z => ω z.1 * (f a z - g a z))) :
    ∀ t ∈ Icc a b, PB p (CS * Real.exp (CS * (t - a)) * A) (fun z => ω z.1 * (f t z - g t z)) := by
  intro t ht
  have hGm : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => 2⁻¹ * (f s z + g s z)) :=
    (hf.meas.add hg.meas).const_mul _
  have hdm : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => f s z - g s z) := hf.meas.sub hg.meas
  have h := hLS.2.2 a b (fun s z => 2⁻¹ * (f s z + g s z)) (fun s z => f s z - g s z) (fun _ _ => 0) ω hab
    hGm hdm measurable_const
    (fun t ht z => by have := hf.nonneg t ht z; have := hg.nonneg t ht z; positivity)
    (fun t ht => by
      have := ((hfb t ht).add (hgb t ht)).smul 2⁻¹
      refine this.mono (le_of_eq ?_)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; ring)
    ?_ hω ⟨W + W, fun t ht => (hfb t ht).sub (hgb t ht)⟩ ?_ t ht A 0 le_rfl hA
    (fun s _ => Eventually.of_forall fun z => by simp)
  · simpa using h
  · intro s hs
    filter_upwards [hgν s hs, (hfb s hs).slice, (hgb s hs).slice] with x hx h1 h2 v
    have e1 : nu (fun w => 2⁻¹ * (f s (x, w) + g s (x, w))) v =
        2⁻¹ * (nu (fun w => f s (x, w)) v + nu (fun w => g s (x, w)) v) := by
      rw [← nu_add hp (slc (cur hf.meas s) x) (slc (cur hg.meas s) x) h1 h2 v]
      unfold nu; rw [← integral_const_mul]; congr 1; ext w; ring
    have h3 : 0 ≤ nu (fun w => f s (x, w)) v :=
      integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg s hs _)
    rw [e1]; linarith [hx v]
  · refine ((sol_mildD hf).sub (sol_mildD hg)).congr ((QQ_meas hf.meas hf.meas).sub (QQ_meas hg.meas hg.meas))
      (((QQ_meas hGm hdm).const_mul 2).add measurable_const) ?_
    intro s hs
    filter_upwards [QQ_diff hp (cur hf.meas s) (cur hg.meas s) (hfb s hs) (hgb s hs)] with z hz
    rw [add_zero]; exact hz

/-! ### Covering the line -/

lemma cover {Y : Set ℝ} (hY : Dense Y) {P : Phase → Prop} (h : ∀ y ∈ Y, ∀ᵐ z : Phase, |z.1 - y| ≤ 1 → P z) :
    ∀ᵐ z : Phase, P z := by
  have h1 : ∀ n : ℤ, ∃ y ∈ Y, |(n : ℝ) - y| < 1 / 2 := fun n => by
    obtain ⟨y, hy, hd⟩ := hY.exists_dist_lt (n : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨y, hy, by rwa [Real.dist_eq] at hd⟩
  choose y hy hd using h1
  have h2 : ∀ᵐ z : Phase, ∀ n : ℤ, |z.1 - y n| ≤ 1 → P z := ae_all_iff.mpr fun n => h (y n) (hy n)
  filter_upwards [h2] with z hz
  refine hz (round z.1) ?_
  have h3 := abs_sub_round z.1
  have h4 := hd (round z.1)
  have h5 := abs_sub_le z.1 (round z.1 : ℝ) (y (round z.1))
  linarith

lemma cover_bound {p ℓ A B : ℝ} (hℓ : 1 ≤ ℓ) {Y : Set ℝ} (hY : Dense Y) {u : Phase → ℝ} {r : ℝ → Phase → ℝ}
    (h : ∀ y ∈ Y, PB p A (fun z => om ℓ y z.1 * (u z - r y z))) (hr : ∀ y ∈ Y, PB p B (r y)) :
    PB p (2 * A + B) u := by
  refine cover hY fun y hy => ?_
  filter_upwards [h y hy, hr y hy] with z h1 h2 h3
  have h4 := om_near hℓ h3
  rw [abs_mul, abs_of_pos (by linarith)] at h1
  have h5 : |u z - r y z| ≤ 2 * A * ang z.2 ^ (-p) := by nlinarith [abs_nonneg (u z - r y z)]
  calc |u z| = |(u z - r y z) + r y z| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * A * ang z.2 ^ (-p) + B * ang z.2 ^ (-p) := add_le_add h5 h2
    _ = _ := by ring

/-! ### Continuation -/

lemma sol_mono {p a b b' : ℝ} (hb : b' ≤ b) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (h : IsSolution 1 p a (Icc a b) f f₀) : IsSolution 1 p a (Icc a b') f f₀ where
  meas := h.meas
  nonneg := fun t ht => h.nonneg t ⟨ht.1, ht.2.trans hb⟩
  bounded := fun T hT => h.bounded T ⟨hT.1, hT.2.trans hb⟩
  init := h.init
  mild := by filter_upwards [h.mild] with z hz t ht; exact hz t ⟨ht.1, ht.2.trans hb⟩

lemma sol_refl {p a W : ℝ} {f₀ : Phase → ℝ} (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z) (hb : PB p W f₀) :
    IsSolution 1 p a (Icc a a) (fun _ => f₀) f₀ where
  meas := cst hm
  nonneg := fun _ _ z => h0 z
  bounded := fun T _ => ⟨W, fun _ _ => (pb_iff hb.nonneg).mpr hb⟩
  init := Eventually.of_forall fun _ => rfl
  mild := Eventually.of_forall fun z t ht => by
    have : t = a := le_antisymm ht.2 ht.1
    subst this
    simp

/-- The local existence with fixed constants. -/
def LocConst (p P W' s₀ : ℝ) : Prop := 0 < s₀ ∧ P ≤ W' ∧ ∀ (a : ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) → PB p P f₀ →
  ∃ f : ℝ → Phase → ℝ, IsSolution 1 p a (Icc a (a + s₀)) f f₀ ∧ ∀ t ∈ Icc a (a + s₀), PB p W' (f t)

lemma exists_Loc {p P : ℝ} (hp : 6 < p) (hP : 1 ≤ P) : ∃ W' s₀ : ℝ, LocConst p P W' s₀ := by
  obtain ⟨C, hC, h⟩ := local_existence hp
  obtain ⟨δ, hδ, h1⟩ := h P hP
  refine ⟨C * P, δ, hδ, by nlinarith, fun a f₀ hm h0 hb => ?_⟩
  obtain ⟨f, hf, hfb⟩ := h1 a f₀ hm h0 ((pb_iff (by linarith)).mpr hb)
  exact ⟨f, hf, fun t ht => (pb_iff (by positivity)).mp (hfb t ht)⟩

/-- **Continuation**: a solution whose datum is near a family of known solutions, one for each point of a dense set, exists as
long as these, and it stays near them. -/
lemma cont {p W ν ℓ CS W' s₀ : ℝ} (hp : 6 < p) (hν : 0 < ν) (hloc : LocConst p (W + 1) W' s₀)
    (hLS : LSConst p W' (ν / 2) ℓ CS) {a b : ℝ} (hab : a ≤ b) {f₀ : Phase → ℝ} (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    {Y : Set ℝ} (hY : Dense Y) {r : ℝ → ℝ → Phase → ℝ} {r₀ : ℝ → Phase → ℝ}
    (hr : ∀ y ∈ Y, IsSolution 1 p a (Icc a b) (r y) (r₀ y) ∧ (∀ t ∈ Icc a b, PB p W (r y t)) ∧
      ∀ t ∈ Icc a b, ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => r y t (x, w)) v) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : 2 * (CS * Real.exp (CS * (b - a)) * δ) ≤ 1)
    (hd : ∀ y ∈ Y, PB p δ (fun z => om ℓ y z.1 * (f₀ z - r y a z))) :
    ∃ f : ℝ → Phase → ℝ, IsSolution 1 p a (Icc a b) f f₀ ∧ (∀ t ∈ Icc a b, PB p (W + 1) (f t)) ∧
      ∀ y ∈ Y, ∀ t ∈ Icc a b, PB p (CS * Real.exp (CS * (t - a)) * δ) (fun z => om ℓ y z.1 * (f t z - r y t z)) := by
  have hCS := hLS.nonneg.2
  have hexp : ∀ t ∈ Icc a b, 2 * (CS * Real.exp (CS * (t - a)) * δ) ≤ 1 := fun t ht => by
    refine le_trans ?_ hsmall
    have : Real.exp (CS * (t - a)) ≤ Real.exp (CS * (b - a)) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hCS.le) hδ
    linarith
  have hcov : ∀ t ∈ Icc a b, ∀ u : Phase → ℝ,
      (∀ y ∈ Y, PB p (CS * Real.exp (CS * (t - a)) * δ) (fun z => om ℓ y z.1 * (u z - r y t z))) → PB p (W + 1) u :=
    fun t ht u hu => (cover_bound hLS.1 hY hu (fun y hy => (hr y hy).2.1 t ht)).mono (by linarith [hexp t ht])
  have hd1 : ∀ y ∈ Y, PB p (CS * Real.exp (CS * (a - a)) * δ) (fun z => om ℓ y z.1 * (f₀ z - r y a z)) :=
    fun y hy => (hd y hy).mono (by rw [sub_self, mul_zero, Real.exp_zero, mul_one]; nlinarith [hLS.2.1])
  have key : ∀ n : ℕ, ∃ f : ℝ → Phase → ℝ, IsSolution 1 p a (Icc a (min (a + n * s₀) b)) f f₀ ∧
      (∀ t ∈ Icc a (min (a + n * s₀) b), PB p (W + 1) (f t)) ∧
      ∀ y ∈ Y, ∀ t ∈ Icc a (min (a + n * s₀) b),
        PB p (CS * Real.exp (CS * (t - a)) * δ) (fun z => om ℓ y z.1 * (f t z - r y t z)) := by
    intro n
    induction n with
    | zero =>
      have e : min (a + ((0 : ℕ) : ℝ) * s₀) b = a := by simp [hab]
      rw [e]
      have hb0 := hcov a (left_mem_Icc.mpr hab) f₀ hd1
      refine ⟨fun _ => f₀, sol_refl hm h0 hb0, fun t _ => hb0, fun y hy t ht => ?_⟩
      have : t = a := le_antisymm ht.2 ht.1
      subst this
      exact hd1 y hy
    | succ n ih =>
      obtain ⟨f, hf, hfb, hfr⟩ := ih
      set T := min (a + n * s₀) b with hT
      set T' := min (a + ((n + 1 : ℕ) : ℝ) * s₀) b with hT'
      have haT : a ≤ T := le_min (by have := hloc.1; nlinarith [Nat.cast_nonneg (α := ℝ) n]) hab
      have hTT' : T ≤ T' := min_le_min (by push_cast; nlinarith [hloc.1]) le_rfl
      have hT'T : T' ≤ T + s₀ := by
        rw [hT, hT']
        rcases le_total (a + n * s₀) b with h | h
        · rw [min_eq_left h]; refine (min_le_left _ _).trans (by push_cast; linarith)
        · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith [hloc.1])
      have hT'b : T' ≤ b := min_le_right _ _
      have hTm : T ∈ Icc a T := right_mem_Icc.mpr haT
      obtain ⟨g, hg, hgb⟩ := hloc.2.2 T (f T) (cur hf.meas T) (hf.nonneg T hTm) (hfb T hTm)
      have hgl := solution_glue hp haT hTT' hf (sol_mono hT'T hg)
      have hglb : ∀ t ∈ Icc a T', PB p W' ((fun t => if t ≤ T then f t else g t) t) := fun t ht => by
        dsimp only
        split_ifs with h
        · exact (hfb t ⟨ht.1, h⟩).mono hloc.2.1
        · exact hgb t ⟨(not_le.mp h).le, ht.2.trans hT'T⟩
      have hsub : ∀ t ∈ Icc a T', t ∈ Icc a b := fun t ht => ⟨ht.1, ht.2.trans hT'b⟩
      have hcmp : ∀ y ∈ Y, ∀ t ∈ Icc a T', PB p (CS * Real.exp (CS * (t - a)) * δ)
          (fun z => om ℓ y z.1 * ((fun t => if t ≤ T then f t else g t) t z - r y t z)) := by
        intro y hy
        obtain ⟨h1, h2, h3⟩ := hr y hy
        refine cmp hp hν hLS (haT.trans hTT') hgl (sol_mono hT'b h1) hglb
          (fun t ht => (h2 t (hsub t ht)).mono (by linarith [hloc.2.1])) (fun t ht => h3 t (hsub t ht)) (om_ok hLS.1 y) ?_
        have h4 : (fun z => om ℓ y z.1 * ((if a ≤ T then f a else g a) z - r y a z)) =ᵐ[volume]
            fun z => om ℓ y z.1 * (f₀ z - r y a z) := by
          rw [if_pos haT]
          filter_upwards [hf.init] with z hz
          rw [hz]
        exact (hd y hy).congr h4.symm
      exact ⟨_, hgl, fun t ht => hcov t (hsub t ht) _ fun y hy => hcmp y hy t ht, hcmp⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / s₀)
  obtain ⟨f, h⟩ := key n
  have e : min (a + (n : ℝ) * s₀) b = b := min_eq_right (by rw [div_le_iff₀ hloc.1] at hn; linarith)
  rw [e] at h
  exact ⟨f, h⟩

end GasFollowsEuler.LayerAux
