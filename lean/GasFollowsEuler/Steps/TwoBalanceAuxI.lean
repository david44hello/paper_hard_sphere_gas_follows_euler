-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPoint

public import GasFollowsEuler.Steps.TwoDense

public import GasFollowsEuler.Steps.EntropyCrudeAuxD

public import GasFollowsEuler.Steps.ErrMomentsAux

import Mathlib.Tactic

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy (Section 10.4): the collisions of a gas that is not near the wave

The states of the reference are any field `S(t, x)` with values in a box.
-/

namespace GasFollowsEuler

namespace TwoBal

open MeasureTheory Set Filter BoltzmannRelaxation EntAux

open scoped ENNReal Topology

/-- The list for a box of densities and temperatures. -/
noncomputable def boxList (m B : ℝ) : RefList where
  m := min 1 (min m (max B 1)⁻¹)
  B := max (max B 1) m⁻¹
  ϖ := 1
  C := 1
  Cl := fun _ => 0

lemma boxList_good {m B : ℝ} (hm : 0 < m) : (boxList m B).Good where
  m_pos := lt_min one_pos (lt_min hm (inv_pos.mpr (by positivity)))
  m_le := min_le_left _ _
  one_le_B := (le_max_right _ _).trans (le_max_left _ _)
  ϖ_pos := one_pos
  ϖ_le := le_rfl
  one_le_C := le_rfl
  Cl_nonneg := fun _ => le_rfl

/-- A constant state is a reference. -/
noncomputable def constRef (S : State) : Ref := ⟨fun _ _ => S.ρ⁻¹, fun _ _ => S.u, fun _ _ => S.θ⟩

lemma constRef_gas (S : State) : (constRef S).gas 0 0 = S.gas := by
  unfold Ref.gas Ref.state constRef
  simp only [inv_inv]

lemma constRef_adm {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) : AdmAt (boxList m B) 1 (constRef S) 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hB1 : B ≤ max B 1 := le_max_left _ _
  have hρ : 0 < S.ρ := hm.trans_le h1
  have ha : (constRef S).a 0 0 = 0 := by simp [Ref.a, constRef]
  have hb : (constRef S).b 0 0 = 0 := by simp [Ref.b, constRef]
  have hr₀ : (constRef S).r₀ 0 0 = 0 := by
    have : (constRef S).pres 0 = fun _ => S.θ / S.ρ⁻¹ := rfl
    unfold Ref.r₀; rw [this]; simp [constRef]
  have hrr : (constRef S).rr 0 0 = 0 := by
    unfold Ref.rr; rw [ha]; simp [Ref.second, constRef]
  exact
    { ε_pos := one_pos
      ε_le := le_rfl
      t_nonneg := le_rfl
      smooth_τ := contDiffAt_const
      smooth_u := contDiffAt_const
      smooth_θ := contDiffAt_const
      box_τ := ⟨(min_le_right _ _).trans ((min_le_right _ _).trans (inv_anti₀ hρ (h2.trans hB1))),
        (inv_anti₀ hm h1).trans (le_max_right _ _)⟩
      box_u := h3.trans (hB1.trans (le_max_left _ _))
      box_θ := ⟨(min_le_right _ _).trans ((min_le_left _ _).trans h4), h5.trans (hB1.trans (le_max_left _ _))⟩
      mass := by rw [ha]; simp [constRef]
      energy := by rw [ha]; simp [constRef]
      a_nonneg := ha.ge
      a_le := by rw [ha]; exact mul_nonneg (by norm_num [boxList]) (slopeA_pos one_pos 0).le
      slopes := by rw [ha, hb, hr₀]; simp [constRef]
      rr_sq := by rw [ha, hrr]; simp }

/-- The moments of a gas and the radius of its bulk, for a reference state in a box. -/
lemma box_moments {m B : ℝ} (hm : 0 < m) :
    ∃ C ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      0 ≤ velEnt g S.gas ∧ dens g * bulkRadius g ≤ C * (1 + velEnt g S.gas) := by
  obtain ⟨C, hC, h⟩ := point_moments (boxList_good (B := B) hm)
  refine ⟨C * C, by nlinarith, fun S hS g hg => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := h 1 _ 0 0 (constRef_adm hm hS) g hg
  rw [constRef_gas] at h1 h2
  have hρ0 : 0 ≤ dens g := integral_nonneg hg.nonneg
  have hT : 0 ≤ tempV g := by
    unfold tempV
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (integral_nonneg fun v => mul_nonneg (by positivity) (hg.nonneg v))
  have h4 : Real.sqrt (tempV g) ≤ 1 + tempV g := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  refine ⟨h1, ?_⟩
  calc dens g * bulkRadius g ≤ dens g * (C * (1 + tempV g)) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) hρ0
        exact mul_le_mul_of_nonneg_left h4 (by linarith)
    _ = C * (dens g * (1 + tempV g)) := by ring
    _ ≤ C * (C * (1 + velEnt g S.gas)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        linarith [abs_nonneg (massFlux g - dens g * (constRef S).u 0 0)]
    _ = _ := by ring

/-- The Maxwellians in a box are below one Gaussian. -/
lemma gas_gauss {m B : ℝ} (hm : 0 < m) : ∃ β > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v : Vec3,
    S.gas v ≤ C₀ * Real.exp (-(2 * β * ‖v - (0 : Vec3)‖ ^ 2)) := by
  set B' : ℝ := max B 1 with hB'
  have hB1 : 1 ≤ B' := le_max_right _ _
  have hBB : B ≤ B' := le_max_left _ _
  have hB0 : 0 < B' := by linarith
  refine ⟨(8 * B')⁻¹, by positivity, B' * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B' / 2), by positivity, fun S hS v => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hθ : 0 < S.θ := hm.trans_le h4
  have hρ : 0 < S.ρ := hm.trans_le h1
  unfold State.gas maxwellian
  rw [sub_zero]
  have hv2 : ‖v‖ ^ 2 ≤ 2 * ‖v - S.u • e1‖ ^ 2 + 2 * B' ^ 2 := by
    have h6 : ‖S.u • e1‖ ≤ B' := by rw [norm_smul, EntAux.e1_norm, mul_one]; exact h3.trans hBB
    have h7 : ‖v‖ ≤ ‖v - S.u • e1‖ + ‖S.u • e1‖ := by
      calc ‖v‖ = ‖(v - S.u • e1) + S.u • e1‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith [norm_nonneg v, norm_nonneg (S.u • e1), norm_nonneg (v - S.u • e1), sq_nonneg (‖v - S.u • e1‖ - ‖S.u • e1‖)]
  have e2 : -‖v - S.u • e1‖ ^ 2 / (2 * S.θ) ≤ B' / 2 + -(2 * (8 * B')⁻¹ * ‖v‖ ^ 2) := by
    have h6 : ‖v - S.u • e1‖ ^ 2 / (2 * B') ≤ ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by
      have : S.θ ≤ B' := h5.trans hBB
      gcongr
    have h7 : 2 * (8 * B')⁻¹ * ‖v‖ ^ 2 - B' / 2 ≤ ‖v - S.u • e1‖ ^ 2 / (2 * B') := by
      rw [le_div_iff₀ (by positivity)]
      have h8 : (2 * (8 * B')⁻¹ * ‖v‖ ^ 2 - B' / 2) * (2 * B') = ‖v‖ ^ 2 / 2 - B' ^ 2 := by field_simp; ring
      rw [h8]; linarith
    rw [neg_div]; linarith
  have e3 : S.ρ * (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) ≤ B' * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) := by
    refine mul_le_mul (h2.trans hBB) ?_ (by positivity) hB0.le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  calc _ ≤ B' * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B' / 2 + -(2 * (8 * B')⁻¹ * ‖v‖ ^ 2)) :=
        mul_le_mul e3 (Real.exp_le_exp.2 e2) (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-- `F = (f - G)₊` is at most `f`, where `f > G`, and zero else. -/
lemma above_cases (G g : Vec3 → ℝ) (v : Vec3) (h0 : 0 ≤ G v) : above G g v = 0 ∨ (G v ≤ g v ∧ above G g v ≤ g v) := by
  unfold above
  rcases le_total (g v) (G v) with h | h
  · left; exact max_eq_right (by linarith)
  · right
    refine ⟨h, ?_⟩
    rw [max_eq_left (by linarith)]; linarith

/-- **Dense gas**, for any field of states in a box. -/
lemma far_general {m B : ℝ} (hm : 0 < m) {κ₀ : ℝ} (hκ : κ₀ ∈ Ioc (0 : ℝ) 1) :
    ∃ Λ₀ ≥ (3 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (p t₀ s t E Λ : ℝ) (I : Set ℝ) (S : ℝ → ℝ → State) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      6 < p → I.OrdConnected → t₀ ∈ I → t ∈ I → t₀ ≤ s → s ≤ t → IsSolution 1 p t₀ I f f₀ → 1 ≤ E →
      (∀ q ∈ Icc s t, Measurable fun z : Phase => (S q z.1).gas z.2) → (∀ q ∈ Icc s t, ∀ x, (S q x).InBox m B) →
      (∀ q ∈ Icc s t, relEnt (f q) (fun z => (S q z.1).gas z.2) ≤ ENNReal.ofReal E) → Λ₀ ≤ Λ →
        (∫⁻ q in Icc s t, ∫⁻ x : ℝ, (open scoped Classical in if velEnt (fun v => f q (x, v)) (S q x).gas ≤ κ₀ then 0 else
            ENNReal.ofReal (dens (fun v => f q (x, v)) ^ 2 * bulkRadius (fun v => f q (x, v))))) ≤
          ENNReal.ofReal (C * (E / Real.log Λ) ^ 2) +
            ENNReal.ofReal (C * (1 + E / Real.log Λ) ^ 2) * totalProd f s t + ENNReal.ofReal (C * Λ * (t - s) * E) := by
  classical
  obtain ⟨β, hβ, C₀, hC₀, hgauss⟩ := gas_gauss (B := B) hm
  obtain ⟨CL, hCL, Λ₁, hΛ₁, hlev⟩ := level_entropy hβ hC₀ (0 : Vec3)
  obtain ⟨CD, hCD, hdense⟩ := dense_gas hβ (0 : Vec3)
  obtain ⟨CM, hCM, hmom⟩ := box_moments (B := B) hm
  have hκ0 := hκ.1
  -- the mass below the level
  have hKi : Integrable fun v : Vec3 => Real.exp (-(β * ‖v - (0 : Vec3)‖ ^ 2)) := by
    have h1 := (ErrAux.integrable_ang_exp 0 hβ).const_mul (Real.exp β)
    refine h1.congr (Eventually.of_forall fun v => ?_)
    simp only [Real.rpow_zero, one_mul, sub_zero]
    rw [← Real.exp_add, ang_sq]; congr 1; ring
  set Kβ : ℝ := ∫ v : Vec3, Real.exp (-(β * ‖v - (0 : Vec3)‖ ^ 2)) with hKβ
  have hKβ0 : 0 ≤ Kβ := integral_nonneg fun v => (Real.exp_pos _).le
  set C₂ : ℝ := 8 * Kβ * (CM * (κ₀⁻¹ + 1)) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set C : ℝ := 19 * CD * CL ^ 2 + C₂ with hC
  have hCL2 : 1 ≤ CL ^ 2 := one_le_pow₀ hCL
  have hCDL : 1 ≤ CD * CL ^ 2 := one_le_mul_of_one_le_of_one_le hCD hCL2
  refine ⟨max 3 Λ₁, le_max_left _ _, C, by rw [hC]; nlinarith, ?_⟩
  intro p t₀ s t E Λ I S f f₀ hp hI ht₀ ht hs hst hf hE hSm hbox hent hΛ
  have hΛ3 : 3 ≤ Λ := (le_max_left _ _).trans hΛ
  have hΛ1 : Λ₁ ≤ Λ := (le_max_right _ _).trans hΛ
  have hlog : 1 ≤ Real.log Λ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hΛ3
  have hlog0 : 0 < Real.log Λ := by linarith
  have hsub : Icc s t ⊆ I := (Icc_subset_Icc_left hs).trans (hI.out ht₀ ht)
  obtain ⟨W, hW⟩ := hf.bounded t ht
  have hslice : ∀ q ∈ Icc s t, ∀ᵐ x : ℝ, VelAdm p (max W 1) fun v => f q (x, v) := fun q hq => by
    have h1 : phaseNorm p (f q) ≤ ENNReal.ofReal (max W 1) :=
      (hW q ⟨hs.trans hq.1, hq.2⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    filter_upwards [phase_ae h1] with x hx using ⟨slice_meas hf.meas q x, fun v => hf.nonneg q (hsub hq) _, hx⟩
  have hGm : ∀ L : ℝ, Measurable (levelG L β (0 : Vec3)) := fun L => by unfold levelG; fun_prop
  have hG0 : ∀ L : ℝ, 0 ≤ L → ∀ v, 0 ≤ levelG L β (0 : Vec3) v := fun L hL v => mul_nonneg hL (Real.exp_pos _).le
  have hGmono : ∀ v, levelG (Λ / 2) β (0 : Vec3) v ≤ levelG Λ β (0 : Vec3) v := fun v =>
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  -- the entropy of the phase space
  have hrm : ∀ q ∈ Icc s t, Measurable fun z : Phase => ENNReal.ofReal (relDensity (f q z) ((S q z.1).gas z.2)) := fun q hq =>
    (relDensity_meas (f_meas hf.meas q) (hSm q hq)).ennreal_ofReal
  have hentI : ∀ q ∈ Icc s t, (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (relDensity (f q (x, v)) ((S q x).gas v))) ≤ ENNReal.ofReal E := by
    intro q hq
    have h1 := hent q hq
    unfold relEnt at h1
    rwa [Measure.volume_eq_prod, lintegral_prod _ (hrm q hq).aemeasurable] at h1
  have hh0 : ∀ q ∈ Icc s t, ∀ x v, 0 ≤ relDensity (f q (x, v)) ((S q x).gas v) := fun q hq x v =>
    relDensity_nonneg' (hf.nonneg q (hsub hq) _) (gas_pos hm (hbox q hq x) v)
  have hlevq : ∀ q ∈ Icc s t, ∀ x v, levelG (Λ / 2) β (0 : Vec3) v ≤ f q (x, v) →
      Real.log Λ * f q (x, v) ≤ CL * relDensity (f q (x, v)) ((S q x).gas v) ∧
        Real.sqrt (Real.log Λ) * ((1 + ‖v‖) * f q (x, v)) ≤ CL * relDensity (f q (x, v)) ((S q x).gas v) := fun q hq x v h =>
    hlev Λ hΛ1 v _ _ (gas_pos hm (hbox q hq x) v) (hgauss _ (hbox q hq x) v) h
  -- the mass above the level
  set M : ℝ := CL * (E / Real.log Λ) with hM
  have hEL : 0 ≤ E / Real.log Λ := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hmass : ∀ q ∈ Icc s t, (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (above (levelG Λ β (0 : Vec3)) (fun v => f q (x, v)) v)) ≤
      ENNReal.ofReal M := by
    intro q hq
    calc _ ≤ ∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (CL / Real.log Λ) * ENNReal.ofReal (relDensity (f q (x, v)) ((S q x).gas v)) := by
          refine lintegral_mono fun x => lintegral_mono fun v => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h0 := hh0 q hq x v
          rcases above_cases (levelG Λ β (0 : Vec3)) (fun v => f q (x, v)) v (hG0 Λ (by linarith) v) with h | ⟨h, h'⟩
          · rw [h]; positivity
          · refine h'.trans ?_
            have h1 := (hlevq q hq x v ((hGmono v).trans h)).1
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog0]
            linarith
      _ = ENNReal.ofReal (CL / Real.log Λ) * ∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (relDensity (f q (x, v)) ((S q x).gas v)) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (CL / Real.log Λ) * ENNReal.ofReal E := by gcongr; exact hentI q hq
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [hM]; ring
  have hfirst : ∀ q ∈ Icc s t, (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β (0 : Vec3)) (fun v => f q (x, v)) v)) ≤
      ENNReal.ofReal (CL * E) := by
    intro q hq
    calc _ ≤ ∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal CL * ENNReal.ofReal (relDensity (f q (x, v)) ((S q x).gas v)) := by
          refine lintegral_mono fun x => lintegral_mono fun v => ?_
          rw [← ENNReal.ofReal_mul (by linarith)]
          apply ENNReal.ofReal_le_ofReal
          have h0 := hh0 q hq x v
          rcases above_cases (levelG (Λ / 2) β (0 : Vec3)) (fun v => f q (x, v)) v (hG0 (Λ / 2) (by linarith) v) with h | ⟨h, h'⟩
          · rw [h, mul_zero]; exact mul_nonneg (by linarith) h0
          · have h1 := (hlevq q hq x v h).2
            have h2 : 1 ≤ Real.sqrt (Real.log Λ) := Real.one_le_sqrt.2 hlog
            have h3 : 0 ≤ (1 + ‖v‖) * f q (x, v) := mul_nonneg (by positivity) (hf.nonneg q (hsub hq) _)
            calc _ ≤ (1 + ‖v‖) * f q (x, v) := mul_le_mul_of_nonneg_left h' (by positivity)
              _ ≤ Real.sqrt (Real.log Λ) * ((1 + ‖v‖) * f q (x, v)) := le_mul_of_one_le_left h3 h2
              _ ≤ _ := h1
      _ = ENNReal.ofReal CL * ∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (relDensity (f q (x, v)) ((S q x).gas v)) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal CL * ENNReal.ofReal E := by gcongr; exact hentI q hq
      _ = _ := by rw [← ENNReal.ofReal_mul (by linarith)]
  have hD := hdense p Λ M t₀ I (Icc s t) f f₀ (by linarith) (by linarith) hM0 hI ht₀ ordConnected_Icc
    (fun q hq => ⟨hsub hq, hs.trans hq.1⟩) hf hmass
  -- the bound at one point
  have hpt : ∀ q ∈ Icc s t, ∀ᵐ x : ℝ, (if velEnt (fun v => f q (x, v)) (S q x).gas ≤ κ₀ then 0 else
      ENNReal.ofReal (dens (fun v => f q (x, v)) ^ 2 * bulkRadius (fun v => f q (x, v)))) ≤
      19 * selfColl (above (levelG Λ β (0 : Vec3)) (fun v => f q (x, v))) +
        ENNReal.ofReal (C₂ * Λ) * ENNReal.ofReal (velEnt (fun v => f q (x, v)) (S q x).gas) := by
    intro q hq
    filter_upwards [hslice q hq] with x hx
    have hfin : VelFin fun v => f q (x, v) := ⟨p, hp, _, hx⟩
    set h : Vec3 → ℝ := fun v => f q (x, v) with hh
    obtain ⟨he0, hm1⟩ := hmom _ (hbox q hq x) h hfin
    have hρ0 : 0 ≤ dens h := integral_nonneg hfin.nonneg
    have hr0 := bulkRadius_nonneg h
    split_ifs with hn
    · exact zero_le
    push Not at hn
    rcases le_total (8 * (Λ * Kβ)) (dens h) with hd | hd
    · refine le_add_right ?_
      have h1 : (∫ v, min (h v) (levelG Λ β (0 : Vec3) v)) ≤ dens h / 8 := by
        have hGi : Integrable (levelG Λ β (0 : Vec3)) := hKi.const_mul Λ
        have h2 : (∫ v, min (h v) (levelG Λ β (0 : Vec3) v)) ≤ ∫ v, levelG Λ β (0 : Vec3) v :=
          integral_mono_of_nonneg (Eventually.of_forall fun v => le_min (hfin.nonneg v) (hG0 Λ (by linarith) v)) hGi
            (Eventually.of_forall fun v => min_le_right _ _)
        have h3 : (∫ v, levelG Λ β (0 : Vec3) v) = Λ * Kβ := integral_const_mul _ _
        rw [h3] at h2; linarith
      have h4 := dense_lower hfin (hGm Λ) (hG0 Λ (by linarith)) h1
      calc ENNReal.ofReal (dens h ^ 2 * bulkRadius h) ≤ ENNReal.ofReal (19 * (7 / 128 * (dens h ^ 2 * bulkRadius h))) := by
            apply ENNReal.ofReal_le_ofReal
            have : 0 ≤ dens h ^ 2 * bulkRadius h := by positivity
            linarith
        _ = 19 * ENNReal.ofReal (7 / 128 * (dens h ^ 2 * bulkRadius h)) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ _ := by gcongr
    · refine le_add_left ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ κ₀⁻¹ * velEnt h (S q x).gas := by rw [← div_eq_inv_mul, one_le_div hκ0]; exact hn.le
      have h2 : dens h * bulkRadius h ≤ CM * (κ₀⁻¹ + 1) * velEnt h (S q x).gas := by
        calc _ ≤ CM * (κ₀⁻¹ * velEnt h (S q x).gas + velEnt h (S q x).gas) := hm1.trans (by gcongr)
          _ = _ := by ring
      have h3 : 0 ≤ dens h * bulkRadius h := by positivity
      calc dens h ^ 2 * bulkRadius h = dens h * (dens h * bulkRadius h) := by ring
        _ ≤ 8 * (Λ * Kβ) * (CM * (κ₀⁻¹ + 1) * velEnt h (S q x).gas) := mul_le_mul hd h2 h3 (by positivity)
        _ = _ := by rw [hC₂]; ring
  -- the entropy as an integral over `x`
  have hex : ∀ q ∈ Icc s t, Measurable (fun x : ℝ => ENNReal.ofReal (velEnt (fun v => f q (x, v)) (S q x).gas)) ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (velEnt (fun v => f q (x, v)) (S q x).gas)) ≤ ENNReal.ofReal E := by
    intro q hq
    refine ⟨((relDensity_meas (f_meas hf.meas q) (hSm q hq)).stronglyMeasurable.integral_prod_right'.measurable).ennreal_ofReal, ?_⟩
    obtain ⟨K, -, hK⟩ := rel_integrable (B := max B 1) hm (le_max_right _ _) hp (le_max_right W 1)
    refine le_trans (lintegral_mono_ae ?_) (hentI q hq)
    filter_upwards [hslice q hq] with x hx
    obtain ⟨b1, b2, b3, b4, b5⟩ := hbox q hq x
    have h4 := (hK (S q x) ⟨b1, b2.trans (le_max_left _ _), b3.trans (le_max_left _ _), b4, b5.trans (le_max_left _ _)⟩ _ hx).2.2.2
    exact h4.ge
  have hq1 : ∀ q ∈ Icc s t, (∫⁻ x : ℝ, (if velEnt (fun v => f q (x, v)) (S q x).gas ≤ κ₀ then 0 else
      ENNReal.ofReal (dens (fun v => f q (x, v)) ^ 2 * bulkRadius (fun v => f q (x, v))))) ≤
      19 * (∫⁻ x : ℝ, selfColl (above (levelG Λ β (0 : Vec3)) (fun v => f q (x, v)))) + ENNReal.ofReal (C₂ * Λ * E) := by
    intro q hq
    refine (lintegral_mono_ae (hpt q hq)).trans ?_
    rw [lintegral_add_right _ ((hex q hq).1.const_mul _), lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (p := C₂ * Λ) (by positivity)]
    gcongr
    exact (hex q hq).2
  have hts : 0 ≤ t - s := by linarith
  refine (setLIntegral_mono' measurableSet_Icc hq1).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num), setLIntegral_const, Real.volume_Icc]
  have hF : (∫⁻ q in Icc s t, ∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β (0 : Vec3)) (fun v => f q (x, v)) v)) ≤
      ENNReal.ofReal (CL * E) * ENNReal.ofReal (t - s) := by
    refine (setLIntegral_mono' measurableSet_Icc hfirst).trans ?_
    rw [setLIntegral_const, Real.volume_Icc]
  have hD' : (∫⁻ q in Icc s t, ∫⁻ x : ℝ, selfColl (above (levelG Λ β (0 : Vec3)) (fun v => f q (x, v)))) ≤
      ENNReal.ofReal (CD * CL ^ 2 * (E / Real.log Λ) ^ 2) + ENNReal.ofReal (CD * CL ^ 2 * (1 + E / Real.log Λ) ^ 2) * totalProd f s t +
        ENNReal.ofReal (CD * CL ^ 2 * Λ * (t - s) * E) := by
    refine hD.trans ?_
    have g1 : ENNReal.ofReal CD * ENNReal.ofReal (M ^ 2) = ENNReal.ofReal (CD * CL ^ 2 * (E / Real.log Λ) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; rw [hM]; ring
    have g2 : ENNReal.ofReal CD * ENNReal.ofReal ((1 + M) ^ 2) ≤ ENNReal.ofReal (CD * CL ^ 2 * (1 + E / Real.log Λ) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 + M ≤ CL * (1 + E / Real.log Λ) := by rw [hM]; nlinarith
      calc CD * (1 + M) ^ 2 ≤ CD * (CL * (1 + E / Real.log Λ)) ^ 2 := by gcongr
        _ = _ := by ring
    have g3 : ENNReal.ofReal CD * (ENNReal.ofReal Λ * (ENNReal.ofReal (CL * E) * ENNReal.ofReal (t - s))) ≤
        ENNReal.ofReal (CD * CL ^ 2 * Λ * (t - s) * E) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : CL ≤ CL ^ 2 := le_self_pow₀ hCL (by norm_num)
      calc _ = CD * CL * (Λ * (t - s) * E) := by ring
        _ ≤ CD * CL ^ 2 * (Λ * (t - s) * E) := by gcongr
        _ = _ := by ring
    calc _ = ENNReal.ofReal CD * ENNReal.ofReal (M ^ 2) + (ENNReal.ofReal CD * ENNReal.ofReal ((1 + M) ^ 2)) * totalProd f s t +
          ENNReal.ofReal CD * (ENNReal.ofReal Λ * ∫⁻ q in Icc s t, ∫⁻ x : ℝ, ∫⁻ v,
            ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β (0 : Vec3)) (fun v => f q (x, v)) v)) := by
          unfold totalProd; ring
      _ ≤ _ := by
          rw [g1]
          refine add_le_add (add_le_add le_rfl (mul_le_mul' g2 le_rfl)) (le_trans ?_ g3)
          gcongr
  refine (add_le_add (mul_le_mul' le_rfl hD') le_rfl).trans ?_
  have h19 : (19 : ℝ≥0∞) = ENNReal.ofReal 19 := by simp
  have hEL2 : 0 ≤ (E / Real.log Λ) ^ 2 := by positivity
  have hEL3 : 0 ≤ (1 + E / Real.log Λ) ^ 2 := by positivity
  have hCD0 : 0 ≤ CD * CL ^ 2 := by linarith
  have hLE : 0 ≤ Λ * (t - s) * E := by positivity
  calc _ = 19 * ENNReal.ofReal (CD * CL ^ 2 * (E / Real.log Λ) ^ 2) + (19 * ENNReal.ofReal (CD * CL ^ 2 * (1 + E / Real.log Λ) ^ 2)) *
        totalProd f s t + (19 * ENNReal.ofReal (CD * CL ^ 2 * Λ * (t - s) * E) + ENNReal.ofReal (C₂ * Λ * E) * ENNReal.ofReal (t - s)) := by ring
    _ ≤ _ := by
        rw [h19, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine add_le_add (add_le_add (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)) (ENNReal.ofReal_le_ofReal ?_)
        · rw [hC]; nlinarith [mul_nonneg hC₂0 hEL2]
        · rw [hC]; nlinarith [mul_nonneg hC₂0 hEL3]
        · rw [hC]; apply le_of_eq; ring

end TwoBal

end GasFollowsEuler
