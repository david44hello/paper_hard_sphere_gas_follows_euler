-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux5

public import GasFollowsEuler.Steps.LayerEstimatesAux7

@[expose] public section

/-! # Tools for the initial layer, 8: homogeneous solutions as references, centers -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma HomV.cur {p : ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomV p φ g₀) (t : ℝ) : Measurable (φ t) :=
  h.meas.comp (measurable_const.prodMk measurable_id)

/-- A homogeneous solution as a solution that begins at the time `a`. -/
lemma homV_sol {p : ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomV p φ g₀) {a b : ℝ} :
    IsSolution 1 p a (Icc a b) (fun t z => φ (t - a) z.2) (fun z => g₀ z.2) where
  meas := h.meas.comp ((measurable_fst.sub_const a).prodMk (measurable_snd.comp measurable_snd))
  nonneg := fun t ht z => h.nonneg _ (sub_nonneg.mpr ht.1) _
  bounded := fun T hT => by
    obtain ⟨W, hW⟩ := h.bdd (T - a) (sub_nonneg.mpr hT.1)
    refine ⟨W, fun t ht => ?_⟩
    have h1 := hW (t - a) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    exact (pb_iff h1.nonneg).mpr (pb_vel.mpr h1)
  init := by
    have h1 := ae_vel.mpr h.init
    filter_upwards [h1] with z hz
    rw [sub_self]; exact hz
  mild := by
    simp only [inv_one, one_mul]
    refine (ae_vel (P := fun v => ∀ t ∈ Icc a b, IntervalIntegrable (fun s => Q (φ (s - a)) v) volume a t ∧
      φ (t - a) v = φ (a - a) v + ∫ s in a..t, Q (φ (s - a)) v)).mpr ?_
    filter_upwards [h.mild] with v hv t ht
    obtain ⟨h1, h2⟩ := hv (t - a) (sub_nonneg.mpr ht.1)
    constructor
    · have h3 := h1.comp_sub_right a
      rwa [zero_add, sub_add_cancel] at h3
    · have h3 := intervalIntegral.integral_comp_sub_right (a := a) (b := t) (fun s => Q (φ s) v) a
      rw [sub_self] at h3
      rw [sub_self]
      exact h2.trans (by rw [← h3])

lemma sol_tr {p a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (h : IsSolution 1 p a (Icc a b) f f₀) (r : ℝ) :
    IsSolution 1 p a (Icc a b) (fun t => tr r (f t)) (tr r f₀) where
  meas := h.meas.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, ((q.2.1 + r, q.2.2) : Phase)))
  nonneg := fun t ht z => h.nonneg t ht _
  bounded := fun T hT => by
    obtain ⟨W, hW⟩ := h.bounded T hT
    refine ⟨max W 0, fun t ht => (pb_iff (le_max_right _ _)).mpr ((pb_of_le (hW t ht)).tr r)⟩
  init := ae_trans h.init r
  mild := by
    have h1 := ae_trans h.mild r
    filter_upwards [h1] with z hz t ht
    have h2 := hz t ht
    have e : ∀ s, z.1 + r + (s - a) * z.2 0 = z.1 + (s - a) * z.2 0 + r := fun s => by ring
    simp only [e] at h2
    exact h2

/-! ### Differences with an arbitrary step -/

lemma db_shift {p b : ℝ} {g : Phase → ℝ} (h : DB p 1 g b) (s : ℝ) : PB p ((1 + |s|) * b) (fun z => tr s g z - g z) := by
  have hb := h.nonneg
  have key : ∀ s : ℝ, 0 ≤ s → PB p ((1 + s) * b) (fun z => tr s g z - g z) := by
    intro s hs
    set n := ⌈s⌉₊ + 1 with hn
    have hn0 : (0 : ℝ) < n := by positivity
    have h1 : s ≤ n := by rw [hn]; push_cast; linarith [Nat.le_ceil s]
    have hr : s / n ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hn0]; exact h1⟩
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0]
      refine Eventually.of_forall fun z => ?_
      have := tp_pos p z.2
      simp only [tr, add_zero, sub_self, abs_zero]; positivity
    · set n' := ⌈s⌉₊ with hn'
      have hn0' : (0 : ℝ) < n' := by exact_mod_cast Nat.ceil_pos.mpr h0
      have hr' : s / n' ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hn0']; exact Nat.le_ceil s⟩
      have h2 := tel1 (h.one hr') n'
      rw [mul_div_cancel₀ _ hn0'.ne'] at h2
      exact h2.mono (mul_le_mul_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hs]) hb)
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact key s hs
  · rw [abs_of_nonpos hs]
    have h1 := ((key (-s) (by linarith)).tr s).smul (-1)
    refine (h1.congr (Eventually.of_forall fun z => ?_)).mono (by rw [abs_neg, abs_one, one_mul])
    unfold tr
    dsimp only
    rw [add_neg_cancel_right]; ring

/-- For almost every `y` the value at `y` can be used as a center. -/
lemma center {p b : ℝ} {g : Phase → ℝ} (hg : Measurable g) (h : DB p 1 g b) :
    ∀ᵐ y : ℝ, ∀ᵐ z : Phase, |g z - g (y, z.2)| ≤ (1 + |z.1 - y|) * b * ang z.2 ^ (-p) := by
  have hT : Measurable (fun v : Vec3 => ang v ^ (-p)) := tp_meas p
  -- the set in the variables `s`, `(y, v)`
  have hS1 : MeasurableSet {q : ℝ × Phase | |g (q.2.1 + q.1, q.2.2) - g (q.2.1, q.2.2)| ≤ (1 + |q.1|) * b * ang q.2.2 ^ (-p)} := by
    refine measurableSet_le (mabs ((hg.comp (by fun_prop)).sub (hg.comp (by fun_prop)))) ?_
    exact ((((mabs measurable_fst).const_add 1).mul_const b)).mul (hT.comp (measurable_snd.comp measurable_snd))
  have h1 : ∀ᵐ w : Phase, ∀ᵐ s : ℝ, |g (w.1 + s, w.2) - g (w.1, w.2)| ≤ (1 + |s|) * b * ang w.2 ^ (-p) := by
    refine (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := (volume : Measure Phase))
      (p := fun s w => |g (w.1 + s, w.2) - g (w.1, w.2)| ≤ (1 + |s|) * b * ang w.2 ^ (-p)) hS1).mp ?_
    exact Eventually.of_forall fun s => db_shift h s
  have h2 := ae_slice h1
  have hS2 : ∀ y : ℝ, MeasurableSet {q : Vec3 × ℝ | |g (q.2, q.1) - g (y, q.1)| ≤ (1 + |q.2 - y|) * b * ang q.1 ^ (-p)} := by
    intro y
    refine measurableSet_le (mabs ((hg.comp (by fun_prop)).sub (hg.comp (by fun_prop)))) ?_
    exact ((((mabs (measurable_snd.sub_const y)).const_add 1).mul_const b)).mul (hT.comp measurable_fst)
  have hS3 : ∀ y : ℝ, MeasurableSet {z : Phase | |g z - g (y, z.2)| ≤ (1 + |z.1 - y|) * b * ang z.2 ^ (-p)} := by
    intro y
    refine measurableSet_le (mabs (hg.sub (hg.comp (by fun_prop)))) ?_
    exact ((((mabs (measurable_fst.sub_const y)).const_add 1).mul_const b)).mul (hT.comp measurable_snd)
  filter_upwards [h2] with y hy
  refine ae_of_slice (hS3 y) ?_
  refine (Measure.ae_ae_comm (μ := (volume : Measure Vec3)) (ν := (volume : Measure ℝ))
    (p := fun v x => |g (x, v) - g (y, v)| ≤ (1 + |x - y|) * b * ang v ^ (-p)) (hS2 y)).mp ?_
  filter_upwards [hy] with v hv
  have h3 := (measurePreserving_sub_right (volume : Measure ℝ) y).quasiMeasurePreserving.ae hv
  filter_upwards [h3] with x hx
  rw [add_sub_cancel] at hx
  exact hx

/-! ### The Maxwellian at each point -/

/-- The Maxwellian of `g(x, ·)`. -/
noncomputable def LMz (g : Phase → ℝ) (z : Phase) : ℝ := locMax (fun v => g (z.1, v)) z.2

lemma mx_meas_par {α : Type*} [MeasurableSpace α] {ρ θ : α → ℝ} {u v : α → Vec3} (h1 : Measurable ρ) (h2 : Measurable θ)
    (h3 : Measurable u) (h4 : Measurable v) : Measurable (fun a => maxwellian (ρ a) (u a) (θ a) (v a)) := by
  unfold maxwellian; fun_prop

lemma dens_meas {g : Phase → ℝ} (hg : Measurable g) : Measurable (fun x : ℝ => dens (fun v => g (x, v))) :=
  hg.stronglyMeasurable.integral_prod_right'.measurable

lemma meanV_meas {g : Phase → ℝ} (hg : Measurable g) : Measurable (fun x : ℝ => meanV (fun v => g (x, v))) := by
  unfold meanV
  have h1 : Measurable (fun z : Phase => g z • z.2) := hg.smul measurable_snd
  exact (dens_meas hg).inv.smul h1.stronglyMeasurable.integral_prod_right'.measurable

lemma tempV_meas {g : Phase → ℝ} (hg : Measurable g) : Measurable (fun x : ℝ => tempV (fun v => g (x, v))) := by
  unfold tempV
  have h1 : Measurable (fun z : Phase => ‖z.2 - meanV (fun v => g (z.1, v))‖ ^ 2 * g z) :=
    ((measurable_snd.sub ((meanV_meas hg).comp measurable_fst)).norm.pow_const 2).mul hg
  exact ((dens_meas hg).const_mul 3).inv.mul h1.stronglyMeasurable.integral_prod_right'.measurable

lemma LMz_meas {g : Phase → ℝ} (hg : Measurable g) : Measurable (LMz g) :=
  mx_meas_par ((dens_meas hg).comp measurable_fst) ((tempV_meas hg).comp measurable_fst)
    ((meanV_meas hg).comp measurable_fst) measurable_snd

/-! ### Covering, for functions of `x` -/

lemma slice_near {p A y : ℝ} {u : Phase → ℝ} {c : Vec3 → ℝ}
    (h : ∀ᵐ z : Phase, |z.1 - y| ≤ 1 → |u z - c z.2| ≤ A * ang z.2 ^ (-p)) :
    ∀ᵐ x : ℝ, |x - y| ≤ 1 → VB p A (fun v => u (x, v) - c v) := by
  filter_upwards [ae_slice h] with x hx h1
  filter_upwards [hx] with v hv
  exact hv h1

lemma cover_x {Y : Set ℝ} (hY : Dense Y) {P : ℝ → Prop} (h : ∀ y ∈ Y, ∀ᵐ x : ℝ, |x - y| ≤ 1 → P x) : ∀ᵐ x : ℝ, P x := by
  have h1 : ∀ᵐ z : Phase, P z.1 := cover hY fun y hy => by
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3))).ae (h y hy)
    rw [← Measure.volume_eq_prod] at h2
    exact h2
  filter_upwards [ae_slice h1] with x hx
  exact hx.exists.choose_spec

lemma near_of_om {p ℓ y A : ℝ} (hℓ : 1 ≤ ℓ) {u : Phase → ℝ} (h : PB p A (fun z => om ℓ y z.1 * u z)) :
    ∀ᵐ z : Phase, |z.1 - y| ≤ 1 → |u z| ≤ 2 * A * ang z.2 ^ (-p) := by
  filter_upwards [h] with z hz h1
  have h2 := om_near hℓ h1
  rw [abs_mul, abs_of_pos (by linarith)] at hz
  nlinarith [abs_nonneg (u z)]

lemma om_meas (ℓ y : ℝ) : Measurable (om ℓ y) := by unfold om; fun_prop

lemma om_ae {p ℓ b y : ℝ} (hℓ : 1 ≤ ℓ) (hb : 0 ≤ b) {g : Phase → ℝ}
    (h : ∀ᵐ z : Phase, |g z - g (y, z.2)| ≤ (1 + |z.1 - y|) * b * ang z.2 ^ (-p)) :
    PB p (ℓ * b) (fun z => om ℓ y z.1 * (g z - g (y, z.2))) := by
  filter_upwards [h] with z hz
  have h1 := om_mul hℓ y z.1
  have h2 := ((om_ok hℓ y).1 z.1).1
  have h3 := tp_pos p z.2
  rw [abs_mul, abs_of_pos h2]
  calc _ ≤ om ℓ y z.1 * ((1 + |z.1 - y|) * b * ang z.2 ^ (-p)) := mul_le_mul_of_nonneg_left hz h2.le
    _ = (om ℓ y z.1 * (1 + |z.1 - y|)) * (b * ang z.2 ^ (-p)) := by ring
    _ ≤ ℓ * (b * ang z.2 ^ (-p)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-- The weight can be taken into the first argument of `Q`. -/
lemma QQ_om (w : ℝ → ℝ) (G g : Phase → ℝ) (z : Phase) : w z.1 * QQ G g z = QQ (fun y => w y.1 * G y) g z :=
  (Qbilin_smul_left (w z.1) (fun v => G (z.1, v)) (fun v => g (z.1, v)) z.2).symm

lemma dense_of_ae {P : ℝ → Prop} (h : ∀ᵐ y : ℝ, P y) : Dense {y | P y} := Measure.dense_of_ae h

/-- The collision frequency of a solution near Maxwellians. -/
lemma dens_near {p d A : ℝ} (hp : 6 < p) {g g' : Vec3 → ℝ} (hg : Measurable g) (hg' : Measurable g') (hb : VB p A g)
    (hb' : VB p A g') (h : VB p d (fun v => g v - g' v)) :
    dens g' - d * ∫ v : Vec3, ang v ^ (-(p - 2)) ≤ dens g := by
  have h1 := (mom_int hp hg hb (measurable_const (a := (1 : ℝ))) (c := 1) one_le').1
  have h2 := (mom_int hp hg' hb' (measurable_const (a := (1 : ℝ))) (c := 1) one_le').1
  have h3 := (mom_int hp (hg.sub hg') h (measurable_const (a := (1 : ℝ))) (c := 1) one_le').2
  simp only [one_mul] at h1 h2 h3
  have h4 : (∫ v, (g - g') v) = dens g - dens g' := integral_sub h1 h2
  rw [h4] at h3
  linarith [(abs_le.mp h3).1]

end GasFollowsEuler.LayerAux
