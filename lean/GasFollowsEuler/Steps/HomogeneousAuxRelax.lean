-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomogeneousAuxScale

public import GasFollowsEuler.Steps.HomogeneousAuxLin

public import GasFollowsEuler.Steps.Close

import Mathlib.Tactic

@[expose] public section

/-! # Uniform convergence of normalized homogeneous solutions -/

namespace GasFollowsEuler.HomAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma HomSol.slice_meas {p t₀ : ℝ} {I : Set ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomSol p t₀ I φ g₀) (t : ℝ) :
    Measurable (φ t) := h.meas.comp (by fun_prop : Measurable fun w : Vec3 => (t, w))

/-- A homogeneous solution can be started again at a later time. -/
lemma HomSol.restart {p e : ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomSol p 0 (Ici 0) φ g₀) (he : 0 ≤ e) :
    HomSol p 0 (Ici 0) (fun t => φ (t + e)) (φ e) := by
  refine ⟨h.meas.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1 + e, q.2)),
    fun t ht v => h.nonneg _ (add_nonneg ht he) v, fun T hT => ?_, Eventually.of_forall fun v => by
      simp only [zero_add], ?_⟩
  · obtain ⟨W, hW, hWb⟩ := h.bounded (T + e) (add_nonneg hT he)
    exact ⟨W, hW, fun t ht => hWb (t + e) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · filter_upwards [h.mild] with v hv t ht
    have ht' : (0 : ℝ) ≤ t := ht
    obtain ⟨h1, h2⟩ := hv e he
    obtain ⟨h3, h4⟩ := hv (t + e) (add_nonneg ht' he)
    have h5 : IntervalIntegrable (fun s => Q (φ s) v) volume e (t + e) := h1.symm.trans h3
    have h6 : IntervalIntegrable (fun s => Q (φ (s + e)) v) volume 0 t := by
      have := h5.comp_add_right e
      simpa using this
    refine ⟨h6, ?_⟩
    have h7 := intervalIntegral.integral_comp_add_right (a := 0) (b := t) (fun s => Q (φ s) v) e
    rw [h7, zero_add, h4, h2, add_assoc, intervalIntegral.integral_add_adjacent_intervals h1 h5]

lemma torus_ae {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3, P v) : ∀ᵐ z : Torus1 × Vec3, P z.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

lemma torus_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Vec3 → E) :
    ∫ z : Torus1 × Vec3, F z.2 = ∫ v, F v := by
  rw [Measure.volume_eq_prod, integral_fun_snd]
  simp [Measure.real, volume_torus1_univ]

/-- A homogeneous solution is a solution on the circle. -/
lemma HomSol.torus {p : ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomSol p 0 (Ici 0) φ g₀) :
    IsMildPlanarSol p fun t (z : Torus1 × Vec3) => φ t z.2 := by
  refine ⟨h.meas.comp (by fun_prop : Measurable fun q : ℝ × (Torus1 × Vec3) => (q.1, q.2.2)),
    fun t ht z => h.nonneg t ht z.2, fun T hT => ?_, ?_⟩
  · obtain ⟨W, hW, hWb⟩ := h.bounded T hT
    refine ⟨W, hW, fun t ht => essSup_le_of_ae_le _ ?_⟩
    filter_upwards [torus_ae (hWb t ht)] with z hz
    exact ENNReal.ofReal_le_ofReal hz
  · filter_upwards [torus_ae h.mild] with z hz t ht
    exact hz t ht

lemma HomSol.datum {p : ℝ} (hp : 6 < p) {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomSol p 0 (Ici 0) φ g₀)
    (h1 : dens g₀ = 1) (h2 : meanV g₀ = 0) (h3 : tempV g₀ = 1) :
    PlanarDatum p (fun z : Torus1 × Vec3 => φ 0 z.2) 1 0 1 := by
  have hm0 := h.slice_meas 0
  refine ⟨hp, hm0.comp measurable_snd, fun z => h.nonneg 0 (mem_Ici.mpr le_rfl) z.2, one_pos, one_pos, ?_, ?_, ?_, ?_⟩
  · obtain ⟨W, hW, hWb⟩ := h.bounded 0 (mem_Ici.mpr le_rfl)
    refine lt_of_le_of_lt (essSup_le_of_ae_le (ENNReal.ofReal W) ?_) ENNReal.ofReal_lt_top
    filter_upwards [torus_ae (hWb 0 ⟨le_rfl, le_rfl⟩)] with z hz
    exact ENNReal.ofReal_le_ofReal hz
  · change ∫ z : Torus1 × Vec3, φ 0 z.2 = 1
    rw [torus_integral (φ 0), integral_congr_ae h.init]; exact h1
  · change ∫ z : Torus1 × Vec3, φ 0 z.2 • z.2 = _
    rw [torus_integral (fun v => φ 0 v • v)]
    have : ∫ v, φ 0 v • v = ∫ v, g₀ v • v := integral_congr_ae (by
      filter_upwards [h.init] with v hv; rw [hv])
    rw [this, smul_zero]
    unfold meanV at h2
    rw [h1, inv_one, one_smul] at h2
    exact h2
  · change ∫ z : Torus1 × Vec3, ‖z.2‖ ^ 2 * φ 0 z.2 = _
    rw [torus_integral (fun v => ‖v‖ ^ 2 * φ 0 v)]
    have : ∫ v, ‖v‖ ^ 2 * φ 0 v = ∫ v, ‖v‖ ^ 2 * g₀ v := integral_congr_ae (by
      filter_upwards [h.init] with v hv; rw [hv])
    rw [this]
    unfold tempV at h3
    rw [h1, h2] at h3
    simp only [sub_zero] at h3
    rw [norm_zero]; linarith

/-- Conservation of density, mean velocity and temperature, and the bound for the entropy production. -/
lemma HomSol.balance (H : CitedInputs) {p : ℝ} (hp : 6 < p) {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ}
    (h : HomSol p 0 (Ici 0) φ g₀) (h1 : dens g₀ = 1) (h2 : meanV g₀ = 0) (h3 : tempV g₀ = 1) :
    (∀ t ≥ 0, dens (φ t) = 1 ∧ meanV (φ t) = 0 ∧ tempV (φ t) = 1) ∧
    ∀ T ≥ 0, ∫⁻ s in Icc 0 T, entProd (φ s) ≤
      ENNReal.ofReal (∫ v, (φ 0 v * Real.log (φ 0 v / stdGas v) - φ 0 v + stdGas v)) := by
  obtain ⟨hc, hd⟩ := lem_H H.gainLoss h.torus (h.datum hp h1 h2 h3)
  constructor
  · intro t ht
    obtain ⟨c1, c2, c3, _⟩ := hc t ht
    have d1 : dens (φ t) = 1 := (torus_integral (φ t)).symm.trans c1
    have d2 : meanV (φ t) = 0 := by
      have : ∫ v, φ t v • v = 0 :=
        ((torus_integral (fun v => φ t v • v)).symm.trans c2).trans (smul_zero _)
      unfold meanV; rw [this, smul_zero]
    refine ⟨d1, d2, ?_⟩
    have : ∫ v, ‖v‖ ^ 2 * φ t v = 3 := by
      refine ((torus_integral (fun v => ‖v‖ ^ 2 * φ t v)).symm.trans c3).trans ?_
      rw [norm_zero]; norm_num
    unfold tempV
    rw [d1, d2]
    simp only [sub_zero]
    rw [this]; norm_num
  · intro T hT
    have h4 := hd 0 T le_rfl hT
    have h5 : ∀ s, dissipation1D (fun z : Torus1 × Vec3 => φ s z.2) = entProd (φ s) := by
      intro s
      unfold dissipation1D entProd
      simp only [lintegral_const, volume_torus1_univ, mul_one]
    simp only [h5] at h4
    refine (le_add_self.trans h4).trans (le_of_eq ?_)
    congr 1
    exact torus_integral (fun v => φ 0 v * Real.log (φ 0 v / stdGas v) - φ 0 v + stdGas v)

lemma std_log : ∃ c : ℝ, ∀ v : Vec3, Real.log (stdGas v) = c - ‖v‖ ^ 2 / 2 := by
  refine ⟨Real.log (1 * (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2)), fun v => ?_⟩
  unfold stdGas maxwellian
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, sub_zero]
  ring

lemma hom_std_int : Integrable stdGas := by
  obtain ⟨W, hW, hWb⟩ := hom_std_bound 7 (by norm_num)
  exact (hom_int_le (by norm_num) hom_std_cont.measurable (fun w => (hom_std_pos w).le)
    (Eventually.of_forall hWb)).1

lemma temp_moment {g : Vec3 → ℝ} (h1 : dens g = 1) (h2 : meanV g = 0) (h3 : tempV g = 1) :
    ∫ v, ‖v‖ ^ 2 * g v = 3 := by
  unfold tempV at h3
  rw [h1, h2] at h3
  simp only [sub_zero] at h3
  linarith

/-- The entropy at the beginning has a bound that depends only on the norm. -/
lemma entropy_init {p P : ℝ} (hp : 6 < p) (hP : 1 ≤ P) : ∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ g : Vec3 → ℝ, VelAdm p P g →
    dens g = 1 → meanV g = 0 → tempV g = 1 →
      ∫ v, (g v * Real.log (g v / stdGas v) - g v + stdGas v) ≤ H₀ := by
  obtain ⟨c, hc⟩ := std_log
  refine ⟨|(Real.log P - c) * 1 + 1 / 2 * 3 + ∫ v, stdGas v|, abs_nonneg _, ?_⟩
  intro g hg h1 h2 h3
  obtain ⟨i0, _, i2⟩ := hom_moments hp hg (by linarith)
  have hb : ∀ᵐ v : Vec3, g v ≤ P := by
    filter_upwards [(hom_velNorm_iff (by linarith) g).mp hg.bound] with v hv
    rw [abs_of_nonneg (hg.nonneg v)] at hv
    exact (hom_unweight.mp hv).trans (hom_bound_const (by linarith) (by linarith) v)
  have h4 : ∫ v, ((Real.log P - c) * g v + 1 / 2 * (‖v‖ ^ 2 * g v) + stdGas v) =
      (Real.log P - c) * 1 + 1 / 2 * 3 + ∫ v, stdGas v := by
    have hd : ∫ v, g v = 1 := h1
    have a1 := integral_add (f := fun v => (Real.log P - c) * g v + 1 / 2 * (‖v‖ ^ 2 * g v)) (g := stdGas)
      ((i0.const_mul _).add (i2.const_mul _)) hom_std_int
    have a2 := integral_add (f := fun v => (Real.log P - c) * g v) (g := fun v => 1 / 2 * (‖v‖ ^ 2 * g v))
      (i0.const_mul _) (i2.const_mul _)
    rw [a1, a2, integral_const_mul, integral_const_mul, temp_moment h1 h2 h3, hd]
  refine le_trans ?_ (h4.le.trans (le_abs_self _))
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun v => relEntropy_integrand_nonneg (hg.nonneg v) (hom_std_pos v))
    (((i0.const_mul _).add (i2.const_mul _)).add hom_std_int) ?_
  filter_upwards [hb] with v hv
  rcases (hg.nonneg v).eq_or_lt with h5 | h5
  · rw [← h5]; simp
  · rw [Real.log_div h5.ne' (hom_std_pos v).ne', hc v]
    have h6 : Real.log (g v) ≤ Real.log P := Real.log_le_log h5 hv
    have h7 := mul_le_mul_of_nonneg_left h6 h5.le
    nlinarith

/-- `Q(g, g)` for `g` with a bounded norm. -/
lemma hom_Q_bound (H : CitedInputs) {p W : ℝ} (hp : 6 < p) (hW : 0 < W) :
    ∃ C ≥ (0 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) → (∀ᵐ w : Vec3, g w ≤ W * ang w ^ (-p)) →
      ∀ v : Vec3, g v ≤ W * ang v ^ (-p) → ang v ^ p * |Q g v| ≤ C * ang v := by
  obtain ⟨η, hη, C, hC, hrhs⟩ := linS_rhs H hp hW
  set I1 := ∫ w : Vec3, ang w ^ (-(p - 1)) with hI1
  have hI1n : 0 ≤ I1 := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  have hC0 : 0 < C := by linarith
  refine ⟨2 * (2 * (W * I1)) * W + C * (W * I1) + C * W, by positivity, ?_⟩
  intro g hg hgn hgb v hv
  have hav := ang_pos v
  have hav1 := one_le_ang v
  have hap : 0 ≤ ang v ^ p := Real.rpow_nonneg hav.le _
  have habs : ∀ w, |g w| = g w := fun w => abs_of_nonneg (hgn w)
  have h1 := hrhs g g hg hg hgn hgb W hW (by simpa only [habs] using hgb) v hv
  simp only [habs] at h1
  have h2 := linS_int_ang_le hp hg hgn hgb
  have h3 : nu g v ≤ 2 * ang v * (W * I1) :=
    (linS_nu_le hp hg hgn hgb v).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hN : 0 ≤ nu g v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hgn w)
  have h4 : ang v ^ p * g v ≤ W := hom_unweight.mpr hv
  have h5 : |2 * Q g v| ≤ |2 * Qbilin g g v + nu g v * g v| + nu g v * g v := by
    have h14 := abs_sub (2 * Qbilin g g v + nu g v * g v) (nu g v * g v)
    rw [add_sub_cancel_right, abs_of_nonneg (mul_nonneg hN (hgn v))] at h14
    rw [hom_Q_eq]; exact h14
  rw [abs_mul, abs_two] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hap
  have h7 : nu g v * (ang v ^ p * g v) ≤ 2 * ang v * (W * I1) * W :=
    mul_le_mul h3 h4 (mul_nonneg hap (hgn v)) (by positivity)
  have h8 : (1 - 2 * η) * nu g v * W ≤ 2 * ang v * (W * I1) * W := by
    refine mul_le_mul_of_nonneg_right ?_ hW.le
    have : 0 ≤ η * nu g v := mul_nonneg hη.1.le hN
    linarith
  have h9 : C * ang v * (∫ w, ang w * g w) ≤ C * ang v * (W * I1) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h10 : C * W / ang v ≤ C * W * ang v :=
    (div_le_self (by positivity) hav1).trans (le_mul_of_one_le_right (by positivity) hav1)
  have h11 : 0 ≤ C * ang v * (W * I1) := by positivity
  have h12 : 0 ≤ C * W * ang v := by positivity
  have h13 : 0 ≤ ang v ^ p * |Q g v| := mul_nonneg hap (abs_nonneg _)
  nlinarith

/-- The data of a normalized solution with a uniform bound. -/
structure NormSol (p W : ℝ) (φ : ℝ → Vec3 → ℝ) (g₀ : Vec3 → ℝ) : Prop where
  sol : HomSol p 0 (Ici 0) φ g₀
  d1 : dens g₀ = 1
  d2 : meanV g₀ = 0
  d3 : tempV g₀ = 1
  bd : ∀ t ≥ 0, ∀ᵐ v : Vec3, φ t v ≤ W * ang v ^ (-p)

/-- The distance `∫ ang |φ(t) - M|`. -/
noncomputable def m1 (φ : ℝ → Vec3 → ℝ) (t : ℝ) : ℝ := ∫ w, ang w * |φ t w - stdGas w|

lemma NormSol.diff_bd {p W W' : ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : NormSol p W φ g₀)
    (hWb : ∀ v : Vec3, stdGas v ≤ W' * ang v ^ (-p)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ v : Vec3, |φ t v - stdGas v| ≤ (W + W') * ang v ^ (-p) := by
  filter_upwards [h.bd t ht] with v hv
  have h1 := h.sol.nonneg t ht v
  have h2 := (hom_std_pos v).le
  have h3 := hWb v
  rw [add_mul, abs_le]
  constructor <;> linarith

lemma m1_lipschitz (H : CitedInputs) {p W : ℝ} (hp : 6 < p) (hW : 0 < W) :
    ∃ L ≥ (0 : ℝ), ∀ φ g₀, NormSol p W φ g₀ → ∀ s ≥ 0, ∀ t ≥ s,
      m1 φ t ≤ m1 φ s + L * (t - s) ∧ m1 φ s ≤ m1 φ t + L * (t - s) := by
  obtain ⟨C, hC, hQ⟩ := hom_Q_bound H hp hW
  obtain ⟨W', hW', hWb⟩ := hom_std_bound p (by linarith)
  set I2 := ∫ w : Vec3, ang w ^ (-(p - 2)) with hI2
  have hI2n : 0 ≤ I2 := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  refine ⟨C * I2, by positivity, ?_⟩
  intro φ g₀ h s hs t hst
  have ht : 0 ≤ t := hs.trans hst
  have hQm : Measurable fun q : ℝ × Vec3 => Q (φ q.1) q.2 := hom_Q_meas h.sol.meas
  have ham := linS_measurable_ang
  have hpt : ∀ᵐ v : Vec3, ang v * |φ t v - φ s v| ≤ C * (t - s) * ang v ^ (-(p - 2)) := by
    have h1 : ∀ᵐ v : Vec3, ∀ᵐ r ∂volume.restrict (Icc s t), ang v ^ p * |Q (φ r) v| ≤ C * ang v := by
      have ha2 : Measurable fun q : ℝ × Vec3 => ang q.2 := ham.comp measurable_snd
      refine hom_ae_swap (P := fun q => ang q.2 ^ p * |Q (φ q.1) q.2| ≤ C * ang q.2)
        (measurableSet_le ((ha2.pow_const p).mul hQm.norm) (ha2.const_mul C)) ?_
      intro r hr
      have hr0 : 0 ≤ r := hs.trans hr.1
      filter_upwards [h.bd r hr0] with v hv
      exact hQ (φ r) (h.sol.slice_meas r) (h.sol.nonneg r hr0) (h.bd r hr0) v hv
    filter_upwards [h1, h.sol.mild] with v hv hm
    obtain ⟨a1, a2⟩ := hm s hs
    obtain ⟨b1, b2⟩ := hm t ht
    have hav := ang_pos v
    have e1 : φ t v - φ s v = ∫ r in s..t, Q (φ r) v := by
      rw [b2, a2, ← intervalIntegral.integral_add_adjacent_intervals a1 (a1.symm.trans b1)]; ring
    have e2 : |∫ r in s..t, Q (φ r) v| ≤ (C * ang v * ang v ^ (-p)) * |t - s| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      rw [uIoc_of_le hst]
      have h2 : ∀ᵐ r ∂volume.restrict (Ioc s t), ang v ^ p * |Q (φ r) v| ≤ C * ang v :=
        ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self (a := s) (b := t)) le_rfl) hv
      rw [ae_restrict_iff' measurableSet_Ioc] at h2
      filter_upwards [h2] with r hr hr'
      rw [Real.norm_eq_abs]
      exact hom_unweight.mp (hr hr')
    rw [abs_of_nonneg (sub_nonneg.mpr hst)] at e2
    rw [e1]
    calc _ ≤ ang v * ((C * ang v * ang v ^ (-p)) * (t - s)) := mul_le_mul_of_nonneg_left e2 hav.le
      _ = C * (t - s) * (ang v ^ (2 : ℝ) * ang v ^ (-p)) := by rw [Real.rpow_two]; ring
      _ = _ := by rw [← Real.rpow_add hav]; congr 2; ring
  have hint : ∀ r ≥ 0, Integrable fun w => ang w * |φ r w - stdGas w| := fun r hr =>
    linS_int_ang hp (g := fun w => |φ r w - stdGas w|)
      (((h.sol.slice_meas r).sub hom_std_cont.measurable).norm) (fun _ => abs_nonneg _) (h.diff_bd hWb hr)
  have hI := (integrable_ang_rpow_neg (show (3 : ℝ) < p - 2 by linarith)).const_mul (C * (t - s))
  have key : ∀ x y, 0 ≤ x → 0 ≤ y → (∀ᵐ v : Vec3, ang v * |φ x v - φ y v| ≤ C * (t - s) * ang v ^ (-(p - 2))) →
      m1 φ x ≤ m1 φ y + C * I2 * (t - s) := by
    intro x y hx hy hxy
    have h2 : m1 φ y + C * I2 * (t - s) =
        ∫ w, (ang w * |φ y w - stdGas w| + C * (t - s) * ang w ^ (-(p - 2))) := by
      rw [integral_add (hint y hy) hI, integral_const_mul]; unfold m1; ring
    rw [h2]
    refine integral_mono_ae (hint x hx) ((hint y hy).add hI) ?_
    filter_upwards [hxy] with v hv
    have h3 : |φ x v - stdGas v| ≤ |φ x v - φ y v| + |φ y v - stdGas v| := abs_sub_le _ _ _
    have h4 := mul_le_mul_of_nonneg_left h3 (ang_pos v).le
    linarith
  refine ⟨key t s ht hs hpt, key s t hs ht ?_⟩
  filter_upwards [hpt] with v hv
  rwa [abs_sub_comm]

/-- Little entropy production means that `∫ ang |φ - M|` is small. -/
lemma m1_of_prod (H : CitedInputs) {p W κ' : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hκ : 0 < κ') :
    ∃ κ > (0 : ℝ), ∀ φ g₀, NormSol p W φ g₀ → ∀ t ≥ 0, entProd (φ t) ≤ ENNReal.ofReal κ → m1 φ t ≤ κ' := by
  obtain ⟨κ, hκ0, hclose⟩ := close_of_entProd H hp hW one_pos hκ
  obtain ⟨W', hW', hWb⟩ := hom_std_bound p (by linarith)
  refine ⟨κ, hκ0, ?_⟩
  intro φ g₀ h t ht hD
  obtain ⟨c1, c2, c3⟩ := (h.sol.balance H hp h.d1 h.d2 h.d3).1 t ht
  have hadm : VelAdm p W (φ t) := by
    refine ⟨h.sol.slice_meas t, h.sol.nonneg t ht, (hom_velNorm_iff (by linarith) _).mpr ?_⟩
    filter_upwards [h.bd t ht] with v hv
    rw [abs_of_nonneg (h.sol.nonneg t ht v)]; exact hom_unweight.mpr hv
  have h1 := hclose (φ t) hadm c1.ge hD
  have e : locMax (φ t) = stdGas := by unfold locMax stdGas; rw [c1, c2, c3]
  rw [e] at h1
  refine le_trans ?_ h1
  have hm : Measurable fun w => |φ t w - stdGas w| := ((h.sol.slice_meas t).sub hom_std_cont.measurable).norm
  have hb := h.diff_bd hWb ht
  unfold m1 wInt
  have h2 := (linS_int_ang_sq hp hm (fun _ => abs_nonneg _) hb).1
  simp only [Real.rpow_two]
  refine integral_mono (linS_int_ang hp hm (fun _ => abs_nonneg _) hb) h2 fun v => ?_
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := one_le_ang v
  nlinarith

/-- There is a time interval, not too late, in which the solution is close to `M` in the norm of `L¹`. -/
lemma quiet_window (H : CitedInputs) {p W P n₀ Lw : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hP : 1 ≤ P) (hn : 0 < n₀)
    (hL : 0 < Lw) : ∃ N : ℕ, ∀ φ g₀, NormSol p W φ g₀ → VelAdm p P g₀ →
      ∃ s₀ ≥ 0, s₀ + Lw ≤ N * Lw ∧ ∀ t ∈ Icc s₀ (s₀ + Lw), m1 φ t ≤ n₀ := by
  obtain ⟨κ, hκ, hprod⟩ := m1_of_prod H hp hW (half_pos hn)
  obtain ⟨L, hL0, hlip⟩ := m1_lipschitz H hp (by linarith : 0 < W)
  obtain ⟨H₀, hH₀, hent⟩ := entropy_init hp hP
  let μ := min Lw (n₀ / (2 * (L + 1)))
  have hμ : 0 < μ := lt_min hL (by positivity)
  have hμL : μ ≤ Lw := min_le_left _ _
  have hLμ : L * μ ≤ n₀ / 2 := by
    have h1 : μ ≤ n₀ / (2 * (L + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (H₀ / (κ * μ))
  rw [div_lt_iff₀ (by positivity)] at hN
  refine ⟨N, fun φ g₀ h hg => ?_⟩
  by_contra! hcon
  obtain ⟨hcons, hbal⟩ := h.sol.balance H hp h.d1 h.d2 h.d3
  have hstart : ∫ v, (φ 0 v * Real.log (φ 0 v / stdGas v) - φ 0 v + stdGas v) ≤ H₀ := by
    obtain ⟨c1, c2, c3⟩ := hcons 0 le_rfl
    refine hent (φ 0) ⟨h.sol.slice_meas 0, h.sol.nonneg 0 (mem_Ici.mpr le_rfl), ?_⟩ c1 c2 c3
    refine (hom_velNorm_iff (by linarith) _).mpr ?_
    filter_upwards [(hom_velNorm_iff (by linarith) g₀).mp hg.bound, h.sol.init] with v h1 h2
    rw [h2]; exact h1
  have hind : ∀ j : ℕ, j ≤ N → ENNReal.ofReal (j * (κ * μ)) ≤ ∫⁻ s in Icc 0 (j * Lw), entProd (φ s) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hj0 : 0 ≤ (j : ℝ) * Lw := by positivity
      have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
      obtain ⟨t, ht, htn⟩ := hcon (j * Lw) hj0 (by nlinarith)
      have ht0 : 0 ≤ t := hj0.trans ht.1
      let a := min t (j * Lw + Lw - μ)
      have ha1 : j * Lw ≤ a := le_min ht.1 (by linarith)
      have ha2 : a ≤ t := min_le_left _ _
      have ha3 : a + μ ≤ j * Lw + Lw := by
        have : a ≤ j * Lw + Lw - μ := min_le_right _ _
        linarith
      have hJ : ∀ x ∈ Ioc a (a + μ), ENNReal.ofReal κ ≤ entProd (φ x) := by
        intro x hx
        have hx0 : 0 ≤ x := hj0.trans (ha1.trans hx.1.le)
        by_contra! hlt
        have h1 := hprod φ g₀ h x hx0 hlt.le
        rcases le_total x t with hxt | hxt
        · have h2 := (hlip φ g₀ h x hx0 t hxt).1
          have h3 : t - x ≤ μ := by
            rcases min_choice t (j * Lw + Lw - μ) with h4 | h4
            · have : a = t := h4
              linarith [hx.1]
            · have : a = j * Lw + Lw - μ := h4
              linarith [hx.1, ht.2]
          have h4 := mul_le_mul_of_nonneg_left h3 hL0
          linarith
        · have h2 := (hlip φ g₀ h t ht0 x hxt).2
          have h3 : x - t ≤ μ := by linarith [hx.2]
          have h4 := mul_le_mul_of_nonneg_left h3 hL0
          linarith
      have hsub : Icc 0 (j * Lw) ∪ Ioc a (a + μ) ⊆ Icc 0 (((j + 1 : ℕ) : ℝ) * Lw) := by
        push_cast
        refine union_subset (Icc_subset_Icc_right (by linarith)) fun x hx => ?_
        exact ⟨hj0.trans (ha1.trans hx.1.le), by linarith [hx.2]⟩
      have hdisj : Disjoint (Icc 0 (j * Lw)) (Ioc a (a + μ)) := by
        rw [Set.disjoint_left]
        intro x hx hx'
        linarith [hx.2, hx'.1]
      calc ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * (κ * μ))
          = ENNReal.ofReal (j * (κ * μ)) + ENNReal.ofReal κ * ENNReal.ofReal μ := by
            rw [← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; push_cast; ring
        _ ≤ (∫⁻ s in Icc 0 (j * Lw), entProd (φ s)) + ∫⁻ s in Ioc a (a + μ), entProd (φ s) := by
            refine add_le_add ih' ?_
            have h1 : (∫⁻ _s in Ioc a (a + μ), ENNReal.ofReal κ) = ENNReal.ofReal κ * ENNReal.ofReal μ := by
              rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left]
            rw [← h1]
            exact setLIntegral_mono' measurableSet_Ioc hJ
        _ = ∫⁻ s in Icc 0 (j * Lw) ∪ Ioc a (a + μ), entProd (φ s) :=
            (lintegral_union measurableSet_Ioc hdisj).symm
        _ ≤ _ := lintegral_mono_set hsub
  have h1 := (hind N le_rfl).trans (hbal (N * Lw) (by positivity))
  have h2 := (ENNReal.ofReal_le_ofReal_iff hH₀).mp (h1.trans (ENNReal.ofReal_le_ofReal hstart))
  linarith

/-- The difference to the Maxwellian. -/
noncomputable def dv (φ : ℝ → Vec3 → ℝ) (t : ℝ) (v : Vec3) : ℝ := 1 * φ t v + (-1) * stdGas v

/-- The coefficient in the equation for the difference. -/
noncomputable def Gv (φ : ℝ → Vec3 → ℝ) (t : ℝ) (v : Vec3) : ℝ := 1 / 2 * φ (max t 0) v + 1 / 2 * stdGas v

lemma dv_eq (φ : ℝ → Vec3 → ℝ) (t : ℝ) (v : Vec3) : dv φ t v = φ t v - stdGas v := by unfold dv; ring

lemma dv_linear (H : CitedInputs) {p W : ℝ} (hp : 6 < p) (hW : 0 < W) {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ}
    (h : NormSol p W φ g₀) {T : ℝ} (hT : 0 ≤ T) : HomLin 0 T (Gv φ) (dv φ) := by
  obtain ⟨W', hW', hWb⟩ := hom_std_bound p (by linarith)
  have hQ : ∀ s ≥ 0, ∀ v, Q (φ s) v = 2 * Qbilin (Gv φ s) (dv φ s) v := by
    intro s hs v
    have hA : 0 ≤ max W W' := hW.le.trans (le_max_left _ _)
    have h1 := hom_Q_sub H hp hA (h.sol.slice_meas s) hom_std_cont.measurable
      (by
        filter_upwards [h.bd s hs] with w hw
        rw [abs_of_nonneg (h.sol.nonneg s hs w)]
        exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (ang_pos w).le _)))
      (Eventually.of_forall fun w => by
        rw [abs_of_pos (hom_std_pos w)]
        exact (hWb w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (ang_pos w).le _))) v
    have h2 : Q stdGas v = 0 := Q_maxwellian_eq_zero 1 1 0 v
    rw [h2, sub_zero] at h1
    rw [h1]
    have e : Gv φ s = fun w => 1 / 2 * φ s w + 1 / 2 * stdGas w := by
      funext w; unfold Gv; rw [max_eq_left hs]
    rw [e]; rfl
  filter_upwards [h.sol.mild] with v hv
  constructor
  · refine (hv T hT).1.congr fun s hs => ?_
    rw [uIoc_of_le hT] at hs
    exact hQ s hs.1.le v
  · intro s hs
    have h1 := (hv s hs.1).2
    have h2 : (∫ r in (0 : ℝ)..s, 2 * Qbilin (Gv φ r) (dv φ r) v) = ∫ r in (0 : ℝ)..s, Q (φ r) v := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.1] at hr
      exact (hQ r hr.1 v).symm
    rw [h2, dv_eq, dv_eq, h1]; ring

set_option maxHeartbeats 1000000 in
/-- If `∫ ang |φ - M|` is small during a long time interval, then the norm of `φ - M` is small at its end. -/
lemma quiet_contraction (H : CitedInputs) {p W r₀ : ℝ} (hp : 6 < p) (hW : 0 < W) (hr₀ : 0 < r₀) :
    ∃ n₀ > (0 : ℝ), ∃ Lw > (0 : ℝ), ∀ φ g₀, NormSol p W φ g₀ → ∀ s₀ ≥ 0,
      (∀ t ∈ Icc s₀ (s₀ + Lw), m1 φ t ≤ n₀) →
        ∀ᵐ v : Vec3, ang v ^ p * |φ (s₀ + Lw) v - stdGas v| ≤ r₀ := by
  obtain ⟨W', hW', hWb⟩ := hom_std_bound p (by linarith)
  obtain ⟨ν, hν, hνl⟩ := hom_std_nu
  have hWW : 0 < W + W' := by linarith
  obtain ⟨η, hη, C, hC, hdec⟩ := hom_decay H hp hWW (half_pos hν)
  have hη0 := hη.1
  have hη1 := hη.2
  have hC0 : 0 < C := by linarith
  let ℓ := Real.log (4 / η) / (ν / 2)
  have h4η : 1 < 4 / η := by rw [lt_div_iff₀ hη0]; linarith
  have hℓ : 0 < ℓ := div_pos (Real.log_pos h4η) (half_pos hν)
  have hexp : Real.exp (-(ν / 2 * ℓ)) = η / 4 := by
    have : ν / 2 * ℓ = Real.log (4 / η) := by simp only [ℓ]; field_simp
    rw [this, ← Real.log_inv, Real.exp_log (by positivity), inv_div]
  let θ := 1 - η / 2
  have hθ0 : 0 < θ := by simp only [θ]; linarith
  have hθ1 : θ < 1 := by simp only [θ]; linarith
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < r₀ / (2 * (W + W')) by positivity) hθ1
  rw [lt_div_iff₀ (by positivity)] at hK
  let n₀ := r₀ * η / (4 * C)
  have hn₀ : 0 < n₀ := by positivity
  have hCn : 2 * C * n₀ / η = r₀ / 2 := by simp only [n₀]; field_simp; ring
  let Lw := ((K + 1 : ℕ) : ℝ) * ℓ
  have hLw : 0 < Lw := by positivity
  refine ⟨n₀, hn₀, Lw, hLw, ?_⟩
  intro φ g₀ h s₀ hs₀ hm
  have hdm : Measurable (Function.uncurry (dv φ)) := by
    have h1 : Measurable fun q : ℝ × Vec3 => φ q.1 q.2 := h.sol.meas
    exact (h1.const_mul 1).add ((hom_std_cont.measurable.comp measurable_snd).const_mul (-1))
  have hGm : Measurable (Function.uncurry (Gv φ)) := by
    have h1 : Measurable fun q : ℝ × Vec3 => φ (max q.1 0) q.2 :=
      h.sol.meas.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (max q.1 0, q.2))
    exact (h1.const_mul _).add ((hom_std_cont.measurable.comp measurable_snd).const_mul _)
  have hGn : ∀ t v, 0 ≤ Gv φ t v := fun t v => by
    have h1 := h.sol.nonneg (max t 0) (le_max_right _ _) v
    have h2 := (hom_std_pos v).le
    unfold Gv; linarith
  have hGb : ∀ t, ∀ᵐ v : Vec3, Gv φ t v ≤ (W + W') * ang v ^ (-p) := by
    intro t
    filter_upwards [h.bd (max t 0) (le_max_right _ _)] with v hv
    have h1 := hWb v
    have h2 : 0 ≤ W * ang v ^ (-p) := mul_nonneg hW.le (Real.rpow_nonneg (ang_pos v).le _)
    have h3 : 0 ≤ W' * ang v ^ (-p) := mul_nonneg hW'.le (Real.rpow_nonneg (ang_pos v).le _)
    unfold Gv; rw [add_mul]; linarith
  have hGν : ∀ t v, ν / 2 * ang v ≤ nu (Gv φ t) v := by
    intro t v
    have ht : (0 : ℝ) ≤ max t 0 := le_max_right _ _
    have hA : W ≤ W + W' := by linarith
    have hA' : W' ≤ W + W' := by linarith
    have h1 : nu (Gv φ t) v = 1 / 2 * nu (φ (max t 0)) v + 1 / 2 * nu stdGas v :=
      hom_nu_lin hp (A := W + W') (h.sol.slice_meas _) hom_std_cont.measurable
        (by
          filter_upwards [h.bd _ ht] with w hw
          rw [abs_of_nonneg (h.sol.nonneg _ ht w)]
          exact hw.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (ang_pos w).le _)))
        (Eventually.of_forall fun w => by
          rw [abs_of_pos (hom_std_pos w)]
          exact (hWb w).trans (mul_le_mul_of_nonneg_right hA' (Real.rpow_nonneg (ang_pos w).le _)))
        (1 / 2) (1 / 2) v
    have h2 : 0 ≤ nu (φ (max t 0)) v :=
      integral_nonneg fun w => mul_nonneg (norm_nonneg _) (h.sol.nonneg _ ht w)
    rw [h1]; linarith [hνl v]
  have hm' : ∀ t ∈ Icc s₀ (s₀ + Lw), ∫ w, ang w * |dv φ t w| ≤ n₀ := by
    intro t ht
    have : (∫ w, ang w * |dv φ t w|) = m1 φ t := by
      unfold m1
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [dv_eq]
    rw [this]; exact hm t ht
  have hk : ∀ k : ℕ, ∀ s ∈ Icc (s₀ + k * ℓ) (s₀ + Lw), ∀ᵐ v : Vec3,
      ang v ^ p * |dv φ s v| ≤ θ ^ k * (W + W') + 2 * C * n₀ / η := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs0 : 0 ≤ s := by have := hs.1; simp at this; linarith
      filter_upwards [h.diff_bd hWb hs0] with v hv
      rw [dv_eq]
      have h1 := hom_unweight.mpr hv
      have h2 : 0 ≤ 2 * C * n₀ / η := by positivity
      simp only [pow_zero, one_mul]; linarith
    | succ k ih =>
      intro s hs
      push_cast at hs
      have hkℓ : 0 ≤ (k : ℝ) * ℓ := by positivity
      have h1 : s₀ + k * ℓ ≤ s - ℓ := by linarith [hs.1]
      have h2 : s - ℓ ≤ s := by linarith
      have h3 : 0 ≤ s - ℓ := by linarith
      have hY : 0 < θ ^ k * (W + W') + 2 * C * n₀ / η := by positivity
      have hY' : ∀ t ∈ Icc (s - ℓ) s, ∀ᵐ v : Vec3,
          ang v ^ p * |dv φ t v| ≤ θ ^ k * (W + W') + 2 * C * n₀ / η :=
        fun t ht => ih t ⟨h1.trans ht.1, ht.2.trans hs.2⟩
      have h4 := hdec (s - ℓ) s (Gv φ) (dv φ) h2 hGm hdm hGn (fun t _ => hGb t) (fun t _ => hGν t)
        ((dv_linear H hp hW h (h3.trans h2)).sub h3 h2 le_rfl) _ hY hY' n₀
        (fun t ht => hm' t ⟨by linarith [ht.1], ht.2.trans hs.2⟩) _ (hY' _ ⟨le_rfl, h2⟩)
      filter_upwards [h4] with v hv
      refine hv.1.trans ?_
      rw [sub_sub_cancel, hexp, pow_succ]
      set Z := θ ^ k * (W + W')
      have hZ : 0 ≤ Z := by positivity
      have e1 : θ ^ k * θ * (W + W') = (1 - η / 2) * Z := by simp only [Z, θ]; ring
      rw [e1]
      have e2 : C * n₀ = η / 2 * (2 * C * n₀ / η) := by field_simp
      have hX : 0 ≤ 2 * C * n₀ / η := by positivity
      set X := 2 * C * n₀ / η
      rw [e2]
      have h5 : 0 ≤ η * Z := by positivity
      have h6 : 0 ≤ η * X := by positivity
      nlinarith
  have hfin := hk (K + 1) (s₀ + Lw) ⟨le_rfl, le_rfl⟩
  filter_upwards [hfin] with v hv
  rw [dv_eq] at hv
  refine hv.trans ?_
  rw [hCn, pow_succ]
  have h1 : θ ^ K * θ * (W + W') ≤ θ ^ K * (W + W') := by
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hθ1.le) hWW.le
  linarith

end GasFollowsEuler.HomAux
