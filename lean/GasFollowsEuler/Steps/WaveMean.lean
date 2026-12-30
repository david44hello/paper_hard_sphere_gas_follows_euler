-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.Global

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.WaveMeanAux

import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Small lemmas -/

/-- The density of the relative entropy bounds the distance of the square roots. -/
private lemma sqrt_sub_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ relDensity a b := by
  unfold relDensity
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0]; simp [Real.sq_sqrt hb.le]
  · set s := Real.sqrt a
    set t := Real.sqrt b
    have hs : 0 < s := Real.sqrt_pos.mpr h0
    have ht : 0 < t := Real.sqrt_pos.mpr hb
    have ea : a = s ^ 2 := (Real.sq_sqrt ha).symm
    have eb : b = t ^ 2 := (Real.sq_sqrt hb.le).symm
    have hl : Real.log (a / b) = -(2 * Real.log (t / s)) := by
      rw [ea, eb, ← div_pow, Real.log_pow, Real.log_div hs.ne' ht.ne', Real.log_div ht.ne' hs.ne']
      push_cast; ring
    have h1 : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : s ^ 2 * Real.log (t / s) ≤ s ^ 2 * (t / s - 1) := by gcongr
    have h3 : s ^ 2 * (t / s - 1) = s * t - s ^ 2 := by field_simp
    rw [hl, ea, eb]
    nlinarith

private lemma abs_sub_le_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ (Real.sqrt a - Real.sqrt b) ^ 2 + 2 * (Real.sqrt b * |Real.sqrt a - Real.sqrt b|) := by
  have ea : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha).symm
  have eb : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb).symm
  set s := Real.sqrt a
  set t := Real.sqrt b
  have ht : 0 ≤ t := Real.sqrt_nonneg b
  have e : a - b = (s - t) ^ 2 + 2 * (t * (s - t)) := by rw [ea, eb]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma box_mono {m B : ℝ} {S : State} (h : S.InBox m B) : S.InBox (min m 1) (max B 1) :=
  WMean.inBox_mono (min_le_left _ _) (le_max_left _ _) h

private lemma solution_unique_forever {p t₀ : ℝ} (hp : 6 < p) {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f f₀) (hg : IsSolution 1 p t₀ (Ici t₀) g f₀) :
    ∀ t ≥ t₀, f t =ᵐ[volume] g t := fun t ht =>
  solution_unique hp ht (Global.isSolution_mono Icc_subset_Ici_self hf) (Global.isSolution_mono Icc_subset_Ici_self hg)
    t ⟨ht, le_rfl⟩

/-- **Proposition 5.5**, the first inequality: the entropy relative to the centered wave stays bounded for all times, with a
constant that does not depend on the norm of the solution. -/
theorem entropy_to_wave {c : RefConst} {m B K : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hK : 1 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ (p W H₂ t₀ : ℝ) (L R : State) (F : Ref) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      6 < p → 1 ≤ H₂ → C * H₂ ≤ t₀ → TracksWave c m B K p W H₂ t₀ L R F y f f₀ →
        ∀ t ≥ t₀, relEnt (f t) (waveGas L R t) ≤ ENNReal.ofReal (C * H₂) := by
  by_cases hc : c.Good
  swap
  · exact ⟨1, le_rfl, fun p W H₂ t₀ L R F y f f₀ _ _ _ hT => absurd hT.good hc⟩
  obtain ⟨m', B', K₀, C₁, hm', hB', hK₀, hC₁, htr⟩ := WMean.gasData_of_tracks hc hm hB hK
  obtain ⟨C, hC, hY⟩ := WMean.young_scaled hm' hB'
  obtain ⟨Cc, hCc, hrel⟩ := XMain.relEnt_change hm' hB'
  set D := 2 * WMean.farC m' B' K₀ C * (1 + WMean.farC m' B' K₀ C) * K₀ ^ 2 * WMean.shiftC m' B' C ^ 2 with hD
  have hfar : 0 ≤ WMean.farC m' B' K₀ C := by unfold WMean.farC; positivity
  have hD0 : 0 ≤ D := by positivity
  have hCD : C₁ ≤ Cc * C₁ + Cc * (D * C₁) := by
    have h1 : 1 * C₁ ≤ Cc * C₁ := by gcongr
    have h2 : 0 ≤ Cc * (D * C₁) := by positivity
    linarith
  refine ⟨Cc * C₁ + Cc * (D * C₁), hC₁.trans hCD, ?_⟩
  intro p W H₂ t₀ L R F y f f₀ hp hH₂ ht₀ hT t ht
  obtain ⟨w, G⟩ := htr p W H₂ t₀ L R F y f f₀ hp hH₂ ((mul_le_mul_of_nonneg_right hCD (by linarith)).trans ht₀) hT
  have h1 := G.dist_int w hC hY ht
  have h2 := hrel (fun x => massWave L R (y t x / t)) (fun x => centeredWave L R (x / t)) (f t) (G.state_meas w ht)
    (WMean.stateMeas_comp w.K0 w.clip (continuous_id.div_const t)) (fun x => w.box _) (fun x => w.cbox _) (G.meas t)
    (G.sol.nonneg t ht) (C₁ * H₂) (D * (C₁ * H₂)) (by positivity) (by positivity) (G.ent t ht) h1
  refine h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

/-- A bound for the entropy bounds the distance in the mean, over a set of `x` of the length `ℓ`. -/
theorem mean_le_relEnt {f g : Phase → ℝ} {D : Set ℝ} {G ℓ h : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 < g z) (hD : MeasurableSet D) (hℓ : 0 ≤ ℓ) (hG : 0 ≤ G) (hh : 0 ≤ h)
    (hvol : volume D ≤ ENNReal.ofReal ℓ) (hmass : ∀ x ∈ D, ∫⁻ v, ENNReal.ofReal (g (x, v)) ≤ ENNReal.ofReal G)
    (hent : relEnt f g ≤ ENNReal.ofReal h) :
    ∫⁻ z in D ×ˢ (univ : Set Vec3), ENNReal.ofReal |f z - g z| ≤ ENNReal.ofReal (h + 2 * Real.sqrt (G * ℓ * h)) := by
  set μ : Measure Phase := volume.restrict (D ×ˢ (univ : Set Vec3)) with hμ
  have hfm : Measurable fun z => Real.sqrt (f z) := hf.sqrt
  have hgm : Measurable fun z => Real.sqrt (g z) := hg.sqrt
  have habs : Measurable fun z => |Real.sqrt (f z) - Real.sqrt (g z)| :=
    continuous_abs.measurable.comp (hfm.sub hgm)
  have hrm : Measurable fun z => ENNReal.ofReal (relDensity (f z) (g z)) := (XMain.relDensity_meas hf hg).ennreal_ofReal
  have hrel : ∀ z, (Real.sqrt (f z) - Real.sqrt (g z)) ^ 2 ≤ relDensity (f z) (g z) := fun z =>
    sqrt_sub_sq_le (hf0 z) (hg0 z)
  have hE : ∫⁻ z, ENNReal.ofReal (relDensity (f z) (g z)) ∂μ ≤ ENNReal.ofReal h :=
    (setLIntegral_le_lintegral _ _).trans hent
  have hM : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≤ ENNReal.ofReal (G * ℓ) := by
    rw [hμ, Measure.volume_eq_prod, setLIntegral_prod _ hg.ennreal_ofReal.aemeasurable]
    calc _ ≤ ∫⁻ _x in D, ENNReal.ofReal G := by
          refine setLIntegral_mono' hD fun x hx => ?_
          rw [Measure.restrict_univ]
          exact hmass x hx
      _ = ENNReal.ofReal G * volume D := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal G * ENNReal.ofReal ℓ := by gcongr
      _ = _ := (ENNReal.ofReal_mul hG).symm
  have hpt : ∀ z, ENNReal.ofReal |f z - g z| ≤ ENNReal.ofReal (relDensity (f z) (g z)) +
      ENNReal.ofReal 2 * (ENNReal.ofReal (Real.sqrt (g z)) * ENNReal.ofReal |Real.sqrt (f z) - Real.sqrt (g z)|) := by
    intro z
    have hr : 0 ≤ relDensity (f z) (g z) := (sq_nonneg _).trans (hrel z)
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add hr (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((abs_sub_le_sqrt (hf0 z) (hg0 z).le).trans (by linarith [hrel z]))
  have hCS : ∫⁻ z, ENNReal.ofReal (Real.sqrt (g z)) * ENNReal.ofReal |Real.sqrt (f z) - Real.sqrt (g z)| ∂μ ≤
      ENNReal.ofReal (Real.sqrt (G * ℓ * h)) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hgm.ennreal_ofReal.aemeasurable
      habs.ennreal_ofReal.aemeasurable
    refine h1.trans ?_
    have h2 : ∫⁻ z, ENNReal.ofReal (Real.sqrt (g z)) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (G * ℓ) := by
      refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) hM
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two, Real.sq_sqrt (hg0 z).le]
    have h3 : ∫⁻ z, ENNReal.ofReal |Real.sqrt (f z) - Real.sqrt (g z)| ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal h := by
      refine le_trans (lintegral_mono fun z => ?_) hE
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
      exact ENNReal.ofReal_le_ofReal (hrel z)
    calc _ ≤ ENNReal.ofReal (G * ℓ) ^ (1 / 2 : ℝ) * ENNReal.ofReal h ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
  calc ∫⁻ z, ENNReal.ofReal |f z - g z| ∂μ
      ≤ ∫⁻ z, (ENNReal.ofReal (relDensity (f z) (g z)) + ENNReal.ofReal 2 *
          (ENNReal.ofReal (Real.sqrt (g z)) * ENNReal.ofReal |Real.sqrt (f z) - Real.sqrt (g z)|)) ∂μ := lintegral_mono hpt
    _ = (∫⁻ z, ENNReal.ofReal (relDensity (f z) (g z)) ∂μ) + ENNReal.ofReal 2 *
          ∫⁻ z, ENNReal.ofReal (Real.sqrt (g z)) * ENNReal.ofReal |Real.sqrt (f z) - Real.sqrt (g z)| ∂μ := by
        rw [lintegral_add_left hrm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal h + ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt (G * ℓ * h)) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hh (by positivity)]

/-- **Proposition 5.5.** Every solution as in Theorem 1.4 stays near the wave in the mean. The constant depends only on `p` and
on a compact set (a box) that contains the states of the wave. -/
theorem wave_in_mean (H : CitedInputs) {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) :
    ∃ C : ℝ, ∀ P h : ℝ, 0 < P → 0 < h → ∃ ts ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B →
      R.InBox m B → (midState L R).InBox m B → ∀ t₀ ≥ ts, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ →
        (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (waveGas L R t₀) ≤ ENNReal.ofReal h →
          IsSolution 1 p t₀ (Ici t₀) f f₀ → ∀ t ≥ t₀,
            relEnt (f t) (waveGas L R t) ≤ ENNReal.ofReal (C * (h + 1)) ∧
            ∀ K' ≥ (1 : ℝ), ∫⁻ z in Icc (-(K' * t)) (K' * t) ×ˢ (univ : Set Vec3), ENNReal.ofReal |f t z - waveGas L R t z| ≤
              ENNReal.ofReal (C * ((h + 1) * K' * t) ^ (1 / 2 : ℝ)) := by
  have hm0 : 0 < min m 1 := lt_min hm zero_lt_one
  have hB0 : 1 ≤ max B 1 := le_max_right _ _
  obtain ⟨c, K, Ce, hK, hCe, hglobal⟩ := global_solution_uniform H hp hm0 (min_le_right _ _) hB0
  obtain ⟨Cw, hCw, hwave⟩ := entropy_to_wave (c := c) hm0 hB0 hK
  obtain ⟨K₀, hK₀, hwp⟩ := WMean.exists_wp hm0 hB0
  have hK₀p : 0 < K₀ := by linarith
  set G := K₀ * max B 1 with hG
  have hG0 : 0 ≤ G := by positivity
  set C₁ := Cw * Ce with hC₁
  have hC₁1 : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le hCw hCe
  set C := C₁ + Real.sqrt C₁ * (1 + 2 * Real.sqrt (2 * G)) with hC
  refine ⟨C, fun P h hP hh => ?_⟩
  obtain ⟨ts, W, hts, -, hglobal⟩ := hglobal (max P 1) h (le_max_right _ _) hh.le
  refine ⟨max ts (C₁ * (h + 1)), hts.trans (le_max_left _ _), ?_⟩
  intro L R hLR hL hR hM t₀ ht₀ f f₀ hf₀m hf₀ hf₀n hf₀h hf t ht
  have ht₀1 : ts ≤ t₀ := (le_max_left _ _).trans ht₀
  have ht₀2 : C₁ * (h + 1) ≤ t₀ := (le_max_right _ _).trans ht₀
  obtain ⟨F, y, g, hT⟩ := hglobal L R hLR (box_mono hL) (box_mono hR) (box_mono hM) t₀ ht₀1 f₀ hf₀m hf₀
    (hf₀n.trans (ENNReal.ofReal_le_ofReal (le_max_left P 1))) hf₀h
  have hH₂ : 1 ≤ Ce * (h + 1) := one_le_mul_of_one_le_of_one_le hCe (by linarith)
  have hE : relEnt (f t) (waveGas L R t) ≤ ENNReal.ofReal (C₁ * (h + 1)) := by
    have h1 := hwave p W (Ce * (h + 1)) t₀ L R F y g f₀ hp hH₂ (by rw [← mul_assoc]; exact ht₀2) hT t ht
    rw [← mul_assoc] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold relEnt
    refine lintegral_congr_ae ?_
    filter_upwards [solution_unique_forever hp hf hT.sol t ht] with z hz
    rw [hz]
  have hS : 0 ≤ Real.sqrt C₁ * (1 + 2 * Real.sqrt (2 * G)) := by positivity
  constructor
  · refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ Real.sqrt C₁ * (1 + 2 * Real.sqrt (2 * G)) * (h + 1) := by positivity
    rw [hC]
    linarith
  intro K' hK'
  have ht1 : 1 ≤ t := (hts.trans ht₀1).trans ht
  have hKt : 0 ≤ K' * t := by positivity
  have w := hwp (min m 1 / K₀) (K₀ * max B 1) (by positivity) le_rfl le_rfl L R hLR (box_mono hL) (box_mono hR)
    (box_mono hM)
  have hwm : Measurable (waveGas L R t) := XMain.gas_field_meas (S := fun x => centeredWave L R (x / t))
    (WMean.stateMeas_comp w.K0 w.clip (continuous_id.div_const t))
  have hN : 0 ≤ C₁ * (h + 1) := by positivity
  have h1 := mean_le_relEnt (f := f t) (g := waveGas L R t) (D := Icc (-(K' * t)) (K' * t)) (G := G)
    (ℓ := 2 * (K' * t)) (h := C₁ * (h + 1)) (hf.meas.comp measurable_prodMk_left) hwm (hf.nonneg t ht)
    (fun z => XMain.box_gas_pos w.m0 (w.cbox _) z.2) measurableSet_Icc (by positivity) hG0 hN
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)) (fun x _ => by
      have hb := w.cbox (x / t)
      have hρ := w.m0.trans_le hb.1
      have hθ := w.m0.trans_le hb.2.2.2.1
      change ∫⁻ v, ENNReal.ofReal ((centeredWave L R (x / t)).gas v) ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal (WMean.integrable_gas hρ hθ)
        (Eventually.of_forall fun v => (XMain.box_gas_pos w.m0 hb v).le)]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hb.2.1)
      exact XMain.dens_gas hθ) hE
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the linear term is at most the square root
  set X := (h + 1) * K' * t with hX
  have hX0 : 0 ≤ X := by positivity
  have hlin : C₁ * (h + 1) ≤ Real.sqrt C₁ * Real.sqrt X := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have h2 : C₁ * (h + 1) ≤ K' * t := (ht₀2.trans ht).trans (by nlinarith)
    calc (C₁ * (h + 1)) ^ 2 = C₁ * (h + 1) * (C₁ * (h + 1)) := sq _
      _ ≤ C₁ * (h + 1) * (K' * t) := by gcongr
      _ = _ := by rw [hX]; ring
  have hroot : Real.sqrt (G * (2 * (K' * t)) * (C₁ * (h + 1))) = Real.sqrt (2 * G) * (Real.sqrt C₁ * Real.sqrt X) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [hX]
    ring
  rw [← Real.sqrt_eq_rpow, hroot]
  have h3 : 0 ≤ C₁ * Real.sqrt X := by positivity
  calc _ ≤ Real.sqrt C₁ * Real.sqrt X + 2 * (Real.sqrt (2 * G) * (Real.sqrt C₁ * Real.sqrt X)) := by gcongr
    _ = Real.sqrt C₁ * (1 + 2 * Real.sqrt (2 * G)) * Real.sqrt X := by ring
    _ ≤ _ := by rw [hC]; linarith

end GasFollowsEuler
