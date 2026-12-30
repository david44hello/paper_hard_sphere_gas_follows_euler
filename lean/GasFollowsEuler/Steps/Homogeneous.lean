-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.HomogeneousAuxScale

public import GasFollowsEuler.Steps.HomogeneousAuxLin

public import GasFollowsEuler.Steps.HomogeneousAuxRelax

public import GasFollowsEuler.Steps.HomogeneousAuxGlob

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open HomAux

/-- **Theorems of [R1]** (Hard-sphere Boltzmann gases varying in one direction, doi 10.5281/zenodo.25767900), for solutions that do
not depend on `x` and whose datum has the density one, the mean velocity zero and the temperature one. `bound` is Theorem 2.1
there: the norm of a solution is bounded for all times in terms of the norm of the datum. `near` is Proposition 5.7: near
the Maxwellian `M` a solution converges to it exponentially fast. -/
structure HomogeneousInputs : Prop where
  bound : ∀ p P : ℝ, 6 < p → 1 ≤ P → ∃ C ≥ (1 : ℝ), ∀ (g₀ : Vec3 → ℝ) (φ : ℝ → Vec3 → ℝ), VelAdm p P g₀ →
    dens g₀ = 1 → meanV g₀ = 0 → tempV g₀ = 1 → IsHomSolution p φ g₀ →
      ∀ t ≥ 0, weightedSupENNVel p (φ t) ≤ ENNReal.ofReal C
  near : ∀ p : ℝ, 6 < p → ∃ lam > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (g₀ : Vec3 → ℝ) (φ : ℝ → Vec3 → ℝ),
    (∃ P : ℝ, VelAdm p P g₀) → dens g₀ = 1 → meanV g₀ = 0 → tempV g₀ = 1 → IsHomSolution p φ g₀ → ∀ d ≤ r₀, 0 ≤ d →
      weightedSupENNVel p (fun v => g₀ v - stdGas v) ≤ ENNReal.ofReal d →
        ∀ t ≥ 0, weightedSupENNVel p (fun v => φ t v - stdGas v) ≤ ENNReal.ofReal (C * Real.exp (-lam * t) * d)

/-- Exponential convergence for normalized data, with constants that depend only on the bound for the norm. -/
private lemma relax_std (H : CitedInputs) (HR : HomogeneousInputs) {p P : ℝ} (hp : 6 < p) (hP : 1 ≤ P) :
    ∃ lam > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (g₀ : Vec3 → ℝ) (φ : ℝ → Vec3 → ℝ), VelAdm p P g₀ → dens g₀ = 1 →
      meanV g₀ = 0 → tempV g₀ = 1 → HomSol p 0 (Ici 0) φ g₀ →
        ∀ t ≥ 0, ∀ᵐ v : Vec3, ang v ^ p * |φ t v - stdGas v| ≤ C * Real.exp (-lam * t) := by
  obtain ⟨W, hW, hbound⟩ := HR.bound p P hp hP
  obtain ⟨lam, hlam, r₀, hr₀, C', hC', hnear⟩ := HR.near p hp
  have hW0 : 0 < W := by linarith
  obtain ⟨n₀, hn₀, Lw, hLw, hcon⟩ := quiet_contraction H hp hW0 hr₀
  obtain ⟨N, hN⟩ := quiet_window H hp hW hP hn₀ hLw
  obtain ⟨W', hW', hWb⟩ := hom_std_bound p (by linarith)
  let T := (N : ℝ) * Lw
  have hT : 0 ≤ T := by positivity
  let A := 1 + C' * r₀ + (W + W')
  have hC'0 : 0 < C' := by linarith
  have hA1 : 1 ≤ A := by
    have : 0 ≤ C' * r₀ + (W + W') := by positivity
    simp only [A]; linarith
  have hE : 1 ≤ Real.exp (lam * T) := Real.one_le_exp (by positivity)
  refine ⟨lam, hlam, A * Real.exp (lam * T), one_le_mul_of_one_le_of_one_le hA1 hE, ?_⟩
  intro g₀ φ hg h1 h2 h3 hφ t ht
  have hbd : ∀ t ≥ 0, ∀ᵐ v : Vec3, φ t v ≤ W * ang v ^ (-p) := by
    intro t ht
    filter_upwards [(hom_velNorm_iff hW0.le _).mp (hbound g₀ φ hg h1 h2 h3 (homSol_iff.mpr hφ) t ht)] with v hv
    rw [abs_of_nonneg (hφ.nonneg t ht v)] at hv
    exact hom_unweight.mp hv
  have hns : NormSol p W φ g₀ := ⟨hφ, h1, h2, h3, hbd⟩
  obtain ⟨s₀, hs₀, hs₁, hquiet⟩ := hN φ g₀ hns hg
  let e := s₀ + Lw
  have he : 0 ≤ e := by positivity
  have heT : e ≤ T := hs₁
  rcases le_total t e with hte | hte
  · filter_upwards [hns.diff_bd hWb ht] with v hv
    refine (hom_unweight.mpr hv).trans ?_
    have h4 : 1 ≤ Real.exp (lam * T) * Real.exp (-lam * t) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left (hte.trans heT) hlam.le
      linarith
    have h5 : W + W' ≤ A := by
      have : 0 ≤ C' * r₀ := by positivity
      simp only [A]; linarith
    calc W + W' ≤ A * 1 := by rw [mul_one]; exact h5
      _ ≤ A * (Real.exp (lam * T) * Real.exp (-lam * t)) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = _ := by ring
  · obtain ⟨c1, c2, c3⟩ := (hφ.balance H hp h1 h2 h3).1 e he
    have hadm : VelAdm p W (φ e) := by
      refine ⟨hφ.slice_meas e, hφ.nonneg e he, (hom_velNorm_iff hW0.le _).mpr ?_⟩
      filter_upwards [hbd e he] with v hv
      rw [abs_of_nonneg (hφ.nonneg e he v)]; exact hom_unweight.mpr hv
    have h4 := hcon φ g₀ hns s₀ hs₀ hquiet
    have h5 := hnear (φ e) (fun s => φ (s + e)) ⟨W, hadm⟩ c1 c2 c3 (homSol_iff.mpr (hφ.restart he)) r₀ le_rfl
      hr₀.le ((hom_velNorm_iff hr₀.le _).mpr h4) (t - e) (by linarith)
    simp only [sub_add_cancel] at h5
    filter_upwards [(hom_velNorm_iff (by positivity) _).mp h5] with v hv
    refine hv.trans ?_
    have h6 : Real.exp (-lam * (t - e)) ≤ Real.exp (lam * T) * Real.exp (-lam * t) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left heT hlam.le
      linarith
    have h7 : C' * r₀ ≤ A := by simp only [A]; linarith
    calc _ = C' * r₀ * Real.exp (-lam * (t - e)) := by ring
      _ ≤ A * (Real.exp (lam * T) * Real.exp (-lam * t)) :=
          mul_le_mul h7 h6 (Real.exp_pos _).le (by linarith)
      _ = _ := by ring

/-- **Lemma 5.9, (i):** the homogeneous solution exists and converges to its Maxwellian, with constants that depend only on the
norm of the datum and on a compact set for density, mean velocity and temperature. -/
theorem homogeneous_relaxation (H : CitedInputs) (HR : HomogeneousInputs) {p m B P : ℝ} (hp : 6 < p) (hm : 0 < m)
    (hP : 1 ≤ P) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ g₀ : Vec3 → ℝ, VelAdm p P g₀ → (gasState g₀).InBox m B →
      meanV g₀ = velU g₀ • e1 →
        (∃ φ : ℝ → Vec3 → ℝ, IsHomSolution p φ g₀) ∧
        ∀ φ : ℝ → Vec3 → ℝ, IsHomSolution p φ g₀ → ∀ t ≥ 0,
          weightedSupENNVel p (fun v => φ t v - (gasState g₀).gas v) ≤ ENNReal.ofReal (C * Real.exp (-lam * t)) := by
  have hp0 : 0 ≤ p := by linarith
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨Λ, hΛ, K, hK, a, ha, hbox⟩ := box_const (B := B) hm
  have hΛp : 1 ≤ Λ ^ p := Real.one_le_rpow hΛ hp0
  have hP' : 1 ≤ Λ ^ p * (K * P) := one_le_mul_of_one_le_of_one_le hΛp (one_le_mul_of_one_le_of_one_le hK hP)
  obtain ⟨lam, hlam, C, hC, hstd⟩ := relax_std H HR hp hP'
  have hlam' : 0 < min (lam * a) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  refine ⟨min (lam * a) (1 / 2), ⟨hlam', lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
    Λ ^ p * K * C, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hΛp hK) hC, ?_⟩
  intro g₀ hg hS hU
  constructor
  · obtain ⟨φ, hφ⟩ := hom_exists H hp hP hg
    exact ⟨φ, homSol_iff.mpr hφ⟩
  · intro φ hφ t ht
    obtain ⟨hρ, hθ, hΛb, hK1, hK2, hα⟩ := hbox _ hS
    obtain ⟨e1, e2, e3⟩ := normG_state hp hP0 hg hρ hθ hU
    have hmain := hstd _ _ (normG_adm hp0 hP0 hΛ hρ hθ hΛb hK1 hg) e1 e2 e3
      (normS_sol hp0 hm hS (homSol_iff.mp hφ)) (t * ((gasState g₀).ρ * Real.sqrt (gasState g₀).θ))
      (mul_nonneg ht (mul_nonneg hρ.le (Real.sqrt_nonneg _)))
    refine (hom_velNorm_iff (by positivity) _).mpr ?_
    filter_upwards [norm_back hp0 hΛ hρ hθ hΛb hK2 (by positivity) hmain] with v hv
    refine hv.trans ?_
    have hexp : Real.exp (-lam * (t * ((gasState g₀).ρ * Real.sqrt (gasState g₀).θ))) ≤
        Real.exp (-min (lam * a) (1 / 2) * t) := by
      refine Real.exp_le_exp.mpr ?_
      have h3 : min (lam * a) (1 / 2) * t ≤ lam * a * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht
      have h4 : lam * a * t ≤ lam * ((gasState g₀).ρ * Real.sqrt (gasState g₀).θ) * t := by gcongr
      linarith
    calc _ ≤ Λ ^ p * K * (C * Real.exp (-min (lam * a) (1 / 2) * t)) := by gcongr
      _ = _ := by ring

/-- **Lemma 5.9, (i)**, the last sentence: near its Maxwellian the homogeneous solution converges with a constant times the
distance at the beginning. -/
theorem homogeneous_near (HR : HomogeneousInputs) {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ r₀ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (g₀ : Vec3 → ℝ) (φ : ℝ → Vec3 → ℝ), (∃ P : ℝ, VelAdm p P g₀) →
      (gasState g₀).InBox m B → meanV g₀ = velU g₀ • e1 → IsHomSolution p φ g₀ → ∀ d ≤ r₀, 0 ≤ d →
        weightedSupENNVel p (fun v => g₀ v - (gasState g₀).gas v) ≤ ENNReal.ofReal d →
          ∀ t ≥ 0, weightedSupENNVel p (fun v => φ t v - (gasState g₀).gas v) ≤ ENNReal.ofReal (C * Real.exp (-lam * t) * d) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨lam, hlam, r₀, hr₀, C, hC, hnear⟩ := HR.near p hp
  obtain ⟨Λ, hΛ, K, hK, a, ha, hbox⟩ := box_const (B := B) hm
  have hΛp : 1 ≤ Λ ^ p := Real.one_le_rpow hΛ hp0
  have hK0 : 0 < K := by linarith
  have hC0 : 0 < C := by linarith
  have hlam' : 0 < min (lam * a) (1 / 2) := lt_min (by positivity) (by norm_num)
  have h1 : 1 ≤ Λ ^ p * K := by nlinarith
  have h2 : 1 ≤ Λ ^ p * K * (C * (Λ ^ p * K)) :=
    one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le hC h1)
  refine ⟨min (lam * a) (1 / 2), ⟨hlam', lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
    r₀ / (Λ ^ p * K), by positivity, Λ ^ p * K * (C * (Λ ^ p * K)), h2, ?_⟩
  intro g₀ φ ⟨P, hP⟩ hS hU hφ d hd hd0 hgd t ht
  have hP' : VelAdm p (max P 0) g₀ :=
    ⟨hP.meas, hP.nonneg, hP.bound.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  obtain ⟨hρ, hθ, hΛb, hK1, hK2, hα⟩ := hbox _ hS
  obtain ⟨e1, e2, e3⟩ := normG_state hp (le_max_right _ _) hP' hρ hθ hU
  have hsol := homSol_iff.mpr (normS_sol hp0 hm hS (homSol_iff.mp hφ))
  have hd' : Λ ^ p * K * d ≤ r₀ := by
    rw [le_div_iff₀ (by positivity)] at hd; linarith
  have hini : weightedSupENNVel p (fun v => normG (gasState g₀) g₀ v - stdGas v) ≤
      ENNReal.ofReal (Λ ^ p * K * d) := by
    refine (hom_velNorm_iff (by positivity) _).mpr ?_
    filter_upwards [(norm_dist hp0 hΛ hρ hθ hΛb g₀ (A := d)).1 ((hom_velNorm_iff hd0 _).mp hgd)] with c hc
    refine hc.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK1 hd0) (by positivity)
  have hmain := hnear _ _ ⟨_, normG_adm hp0 (le_max_right _ _) hΛ hρ hθ hΛb hK1 hP'⟩ e1 e2 e3 hsol _ hd'
    (by positivity) hini (t * ((gasState g₀).ρ * Real.sqrt (gasState g₀).θ))
    (mul_nonneg ht (mul_nonneg hρ.le (Real.sqrt_nonneg _)))
  have hA : 0 ≤ C * Real.exp (-lam * (t * ((gasState g₀).ρ * Real.sqrt (gasState g₀).θ))) * (Λ ^ p * K * d) := by
    positivity
  refine (hom_velNorm_iff (by positivity) _).mpr ?_
  filter_upwards [norm_back hp0 hΛ hρ hθ hΛb hK2 hA ((hom_velNorm_iff hA _).mp hmain)] with v hv
  refine hv.trans ?_
  have hexp : Real.exp (-lam * (t * ((gasState g₀).ρ * Real.sqrt (gasState g₀).θ))) ≤
      Real.exp (-min (lam * a) (1 / 2) * t) := by
    refine Real.exp_le_exp.mpr ?_
    have h3 : min (lam * a) (1 / 2) * t ≤ lam * a * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht
    have h4 : lam * a * t ≤ lam * ((gasState g₀).ρ * Real.sqrt (gasState g₀).θ) * t := by gcongr
    linarith
  calc _ ≤ Λ ^ p * K * (C * Real.exp (-min (lam * a) (1 / 2) * t) * (Λ ^ p * K * d)) := by gcongr
    _ = _ := by ring

end GasFollowsEuler
