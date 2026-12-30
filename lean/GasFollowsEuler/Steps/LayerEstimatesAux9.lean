-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux8

@[expose] public section

/-! # Tools for the initial layer, 9: one step of a fixed length near local equilibrium -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma DB.congr {p B : ℝ} {k : ℕ} {g g' : Phase → ℝ} (h : DB p k g B) (hg : g =ᵐ[volume] g') : DB p k g' B :=
  fun rs h1 h2 => (h rs h1 h2).congr (dl_congr rs hg)

/-- The difference `f(x + r) - f(x)` follows the difference of two homogeneous solutions near a center. -/
lemma d1_lin {p CQ W ν ℓ CS : ℝ} (hp : 6 < p) (hC : QConst p CQ) (hν : 0 < ν) (hLS : LSConst p W (ν / 2) ℓ CS) {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p a (Icc a b) f f₀)
    (hfb : ∀ t ∈ Icc a b, PB p W (f t)) (hfν : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => f t (x, w)) v)
    {Φ₁ Φ₂ : ℝ → Vec3 → ℝ} {k₁ k₂ : Vec3 → ℝ} (hΦ₁ : HomV p Φ₁ k₁) (hΦ₂ : HomV p Φ₂ k₂) {M : Vec3 → ℝ} (hM : Measurable M)
    {W₀ : ℝ} (hMb : VB p W₀ M) {r y A₁ A₂ A₃ A₄ : ℝ} (h1 : ∀ t ≥ 0, VB p A₃ (fun v => Φ₁ t v - M v))
    (h2 : ∀ t ≥ 0, VB p A₃ (fun v => Φ₂ t v - M v))
    (hA₁ : ∀ t ∈ Icc a b, PB p A₁ (fun z => om ℓ y z.1 * (f t z - M z.2)))
    (hA₂ : ∀ t ∈ Icc a b, PB p A₂ (fun z => tr r (f t) z - f t z))
    (h0 : PB p A₄ (fun z => om ℓ y z.1 * (tr r (f a) z - f a z - (Φ₁ (a - a) z.2 - Φ₂ (a - a) z.2)))) :
    ∀ t ∈ Icc a b, PB p (CS * Real.exp (CS * (t - a)) * (A₄ + 2 * (CQ * (A₁ + A₂ + A₃) * (2 * A₃))))
      (fun z => om ℓ y z.1 * (tr r (f t) z - f t z - (Φ₁ (t - a) z.2 - Φ₂ (t - a) z.2))) := by
  intro t ht
  have haa : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hC0 := hC.1
  have hA10 := (hA₁ a haa).nonneg
  have hA20 := (hA₂ a haa).nonneg
  have hA30 := (h1 0 le_rfl).nonneg
  have hsub : ∀ s ∈ Icc a b, 0 ≤ s - a := fun s hs => sub_nonneg.mpr hs.1
  have hS1 := homV_sol hΦ₁ (a := a) (b := b)
  have hS2 := homV_sol hΦ₂ (a := a) (b := b)
  have hfr := sol_tr hf r
  have mf := hf.meas
  have mr := hfr.meas
  have m1 := hS1.meas
  have m2 := hS2.meas
  have mG : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => 2⁻¹ * (tr r (f s) z + f s z)) := (mr.add mf).const_mul _
  have mH : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => 2⁻¹ * (Φ₁ (s - a) z.2 + Φ₂ (s - a) z.2)) :=
    (m1.add m2).const_mul _
  have md : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => tr r (f s) z - f s z) := mr.sub mf
  have mh : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => Φ₁ (s - a) z.2 - Φ₂ (s - a) z.2) := m1.sub m2
  have mu : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => tr r (f s) z - f s z - (Φ₁ (s - a) z.2 - Φ₂ (s - a) z.2)) :=
    md.sub mh
  have mD : Measurable (Function.uncurry fun (s : ℝ) (z : Phase) => 2⁻¹ * (tr r (f s) z + f s z) -
      2⁻¹ * (Φ₁ (s - a) z.2 + Φ₂ (s - a) z.2)) := mG.sub mH
  -- bounds
  have bM : PB p W₀ (fun z : Phase => M z.2) := pb_vel.mpr hMb
  have b1 : ∀ s ∈ Icc a b, PB p A₃ (fun z : Phase => Φ₁ (s - a) z.2 - M z.2) := fun s hs => pb_vel.mpr (h1 _ (hsub s hs))
  have b2 : ∀ s ∈ Icc a b, PB p A₃ (fun z : Phase => Φ₂ (s - a) z.2 - M z.2) := fun s hs => pb_vel.mpr (h2 _ (hsub s hs))
  have b1' : ∀ s ∈ Icc a b, PB p (A₃ + W₀) (fun z : Phase => Φ₁ (s - a) z.2) := fun s hs =>
    ((b1 s hs).add bM).congr (Eventually.of_forall fun z => by ring)
  have b2' : ∀ s ∈ Icc a b, PB p (A₃ + W₀) (fun z : Phase => Φ₂ (s - a) z.2) := fun s hs =>
    ((b2 s hs).add bM).congr (Eventually.of_forall fun z => by ring)
  have bh : ∀ s ∈ Icc a b, PB p (2 * A₃) (fun z : Phase => Φ₁ (s - a) z.2 - Φ₂ (s - a) z.2) := fun s hs =>
    (((b1 s hs).sub (b2 s hs)).congr (Eventually.of_forall fun z => by ring)).mono (by linarith)
  have bG : ∀ s ∈ Icc a b, PB p W (fun z => 2⁻¹ * (tr r (f s) z + f s z)) := fun s hs => by
    refine ((((hfb s hs).tr r).add (hfb s hs)).smul 2⁻¹).mono (le_of_eq ?_)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; ring
  have bH : ∀ s ∈ Icc a b, PB p (A₃ + W₀) (fun z : Phase => 2⁻¹ * (Φ₁ (s - a) z.2 + Φ₂ (s - a) z.2)) := fun s hs => by
    refine (((b1' s hs).add (b2' s hs)).smul 2⁻¹).mono (le_of_eq ?_)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; ring
  have key := hLS.2.2 a b (fun s z => 2⁻¹ * (tr r (f s) z + f s z))
    (fun s z => tr r (f s) z - f s z - (Φ₁ (s - a) z.2 - Φ₂ (s - a) z.2))
    (fun s z => 2 * QQ (fun z => 2⁻¹ * (tr r (f s) z + f s z) - 2⁻¹ * (Φ₁ (s - a) z.2 + Φ₂ (s - a) z.2))
      (fun z => Φ₁ (s - a) z.2 - Φ₂ (s - a) z.2) z) (om ℓ y) hab mG mu ((QQ_meas mD mh).const_mul 2)
    (fun s hs z => by
      have h3 := hf.nonneg s hs z
      have h4 := hf.nonneg s hs (z.1 + r, z.2)
      have h5 : 0 ≤ tr r (f s) z := h4
      positivity) bG ?_ (om_ok hLS.1 y)
    ⟨A₂ + 2 * A₃, fun s hs => (hA₂ s hs).sub (bh s hs)⟩ ?_ t ht A₄ (2 * (CQ * (A₁ + A₂ + A₃) * (2 * A₃))) (by positivity) h0 ?_
  · exact key
  · intro s hs
    have h3 : ∀ᵐ x : ℝ, VB p W (fun v => f s (x + r, v)) := ((hfb s hs).trans r).slice
    filter_upwards [hfν s hs, (hfb s hs).slice, h3] with x hx k1 k2 v
    have e1 : nu (fun w => 2⁻¹ * (tr r (f s) (x, w) + f s (x, w))) v =
        2⁻¹ * (nu (fun w => f s (x + r, w)) v + nu (fun w => f s (x, w)) v) := by
      rw [← nu_add hp (slc (cur mf s) (x + r)) (slc (cur mf s) x) k2 k1 v]
      unfold nu; rw [← integral_const_mul]; congr 1; ext w; unfold tr; ring
    have h4 : 0 ≤ nu (fun w => f s (x + r, w)) v :=
      integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg s hs _)
    rw [e1]; linarith [hx v]
  · have hD := ((sol_mildD hfr).sub (sol_mildD hf)).sub ((sol_mildD hS1).sub (sol_mildD hS2))
    refine hD.congr (((QQ_meas mr mr).sub (QQ_meas mf mf)).sub ((QQ_meas m1 m1).sub (QQ_meas m2 m2)))
      (((QQ_meas mG mu).const_mul 2).add ((QQ_meas mD mh).const_mul 2)) ?_
    intro s hs
    filter_upwards [QQ_diff hp (cur mr s) (cur mf s) ((hfb s hs).tr r) (hfb s hs),
      QQ_diff hp (cur m1 s) (cur m2 s) (b1' s hs) (b2' s hs),
      QQ_sub_right hp (cur md s) (cur mh s) (cur mG s) (hA₂ s hs) (bh s hs) (bG s hs),
      QQ_sub_left hp (cur mG s) (cur mH s) (cur mh s) (bG s hs) (bH s hs) (bh s hs)] with z e1 e2 e3 e4
    have e1' : QQ (tr r (f s)) (tr r (f s)) z - QQ (f s) (f s) z =
      2 * QQ (fun y => 2⁻¹ * (tr r (f s) y + f s y)) (fun y => tr r (f s) y - f s y) z := e1
    rw [e1', e2, e3, e4]; ring
  · intro s hs
    have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    have hom : ∀ x, 0 < om ℓ y x ∧ om ℓ y x ≤ 1 := (om_ok hLS.1 y).1
    have c1 : PB p (A₁ + A₂ + A₃) (fun z => om ℓ y z.1 * (2⁻¹ * (tr r (f s) z + f s z) - 2⁻¹ * (Φ₁ (s - a) z.2 + Φ₂ (s - a) z.2))) := by
      filter_upwards [hA₁ s hs', hA₂ s hs', b1 s hs', b2 s hs'] with z d1 d2 d3 d4
      have hT := tp_pos p z.2
      obtain ⟨o1, o2⟩ := hom z.1
      have e : om ℓ y z.1 * (2⁻¹ * (tr r (f s) z + f s z) - 2⁻¹ * (Φ₁ (s - a) z.2 + Φ₂ (s - a) z.2)) =
          om ℓ y z.1 * (f s z - M z.2) + om ℓ y z.1 * (2⁻¹ * (tr r (f s) z - f s z) - 2⁻¹ * (Φ₁ (s - a) z.2 - M z.2) -
            2⁻¹ * (Φ₂ (s - a) z.2 - M z.2)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have f1 : |om ℓ y z.1 * (2⁻¹ * (tr r (f s) z - f s z) - 2⁻¹ * (Φ₁ (s - a) z.2 - M z.2) - 2⁻¹ * (Φ₂ (s - a) z.2 - M z.2))| ≤
          2⁻¹ * (A₂ * ang z.2 ^ (-p)) + 2⁻¹ * (A₃ * ang z.2 ^ (-p)) + 2⁻¹ * (A₃ * ang z.2 ^ (-p)) := by
        rw [abs_mul, abs_of_pos o1]
        refine (mul_le_of_le_one_left (abs_nonneg _) o2).trans ?_
        rw [abs_le] at d2 d3 d4 ⊢
        constructor <;> linarith [d2.1, d2.2, d3.1, d3.2, d4.1, d4.2]
      have f2 : 0 ≤ A₂ * ang z.2 ^ (-p) := by positivity
      calc _ ≤ A₁ * ang z.2 ^ (-p) + (2⁻¹ * (A₂ * ang z.2 ^ (-p)) + 2⁻¹ * (A₃ * ang z.2 ^ (-p)) + 2⁻¹ * (A₃ * ang z.2 ^ (-p))) :=
            add_le_add d1 f1
        _ ≤ _ := by linarith
    have mom' : Measurable (fun z : Phase => om ℓ y z.1 * (2⁻¹ * (tr r (f s) z + f s z) - 2⁻¹ * (Φ₁ (s - a) z.2 + Φ₂ (s - a) z.2))) :=
      ((om_meas ℓ y).comp measurable_fst).mul (cur mD s)
    filter_upwards [QQ_le hC mom' (cur mh s) c1 (bh s hs')] with z hz
    rw [mul_left_comm, QQ_om, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (by norm_num)

end GasFollowsEuler.LayerAux
