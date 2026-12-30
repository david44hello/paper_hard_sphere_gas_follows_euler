-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Proofs.PartB_Linear

import all BoltzmannRelaxation.Proofs.PartB_NearBase

import all BoltzmannRelaxation.Proofs.PartB_Linear

@[expose] public section

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal RealInnerProductSpace Topology

/-! ### Module 2B: Local/Global Projections, Separability, and Exponential `Y`-Decay -/

private lemma linBasis_bound {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ i : Fin 5, ∀ v : Vec3, |linBasis m0 temp u i v| ≤ Ce * ang v ^ 2 := by
  obtain ⟨_, _, hpos⟩ := linRawBasis_ortho_and_pos hm0 htemp (u := u)
  obtain ⟨Cb, hCb, hbd⟩ := linRawBasis_bound u temp
  let M := maxwellian m0 u temp
  let α : Fin 5 → ℝ := fun i => (Real.sqrt (∫ w, linRawBasis u temp i w ^ 2 * M w))⁻¹
  let Amax : ℝ := ∑ i : Fin 5, α i
  have hAmax : 0 < Amax :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))) Finset.univ_nonempty
  refine ⟨Amax * Cb, mul_pos hAmax hCb, fun i v => ?_⟩
  unfold linBasis
  have hαi : 0 ≤ α i := (inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))).le
  have hle : α i ≤ Amax :=
    Finset.single_le_sum (fun j _ => (inv_pos.mpr (Real.sqrt_pos.mpr (hpos j))).le) (Finset.mem_univ i)
  rw [abs_mul, abs_of_nonneg hαi]
  calc α i * |linRawBasis u temp i v|
      ≤ Amax * (Cb * ang v ^ 2) := mul_le_mul hle (hbd i v) (abs_nonneg _) hAmax.le
    _ = Amax * Cb * ang v ^ 2 := by ring

private lemma linBasis_xBound {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 5,
      LinXBound (maxwellian m0 u temp) C (fun v => linBasis m0 temp u i v * maxwellian m0 u temp v) := by
  let M := maxwellian m0 u temp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  obtain ⟨Ce, hCe, hbd⟩ := linBasis_bound hm0 htemp (u := u)
  let K8 := nearEnvelope 8 (m0, u, temp)
  have hK8 : 0 < K8 := mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp) (Real.exp_pos _)
  refine ⟨Ce * Real.sqrt K8, mul_pos hCe (Real.sqrt_pos.mpr hK8), fun i => ?_⟩
  refine ⟨(measurable_const.mul (linRawBasis_cont u temp i).measurable).mul hMm, fun v => ?_⟩
  unfold linXWeight
  rw [abs_mul, abs_of_pos (hMp v)]
  have hsqrt : Real.sqrt (M v) * ang v ^ 4 ≤ Real.sqrt K8 := by
    have hM8 : ang v ^ (8 : ℝ) * M v ≤ K8 :=
      near_envelope_bound (by norm_num) (p := (m0, u, temp)) hm0 htemp v
    have hsq : (Real.sqrt (M v) * ang v ^ 4) ^ 2 = ang v ^ (8 : ℝ) * M v := by
      have ha := ang_pos v
      have hp : (ang v ^ 4) ^ 2 = ang v ^ (8 : ℝ) := by
        rw [← pow_mul, show (4 : ℕ) * 2 = 8 by norm_num, ← Real.rpow_natCast (ang v) 8]; norm_num
      rw [mul_pow, Real.sq_sqrt (hMp v).le, hp, mul_comm]
    have h1 := Real.sqrt_le_sqrt hM8
    rwa [← hsq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (ang_pos v).le 4))] at h1
  have hcancel : ang v ^ 2 / Real.sqrt (M v) * (|linBasis m0 temp u i v| * M v) =
      ang v ^ 2 * |linBasis m0 temp u i v| * Real.sqrt (M v) := by
    have hr := (Real.sqrt_pos.mpr (hMp v)).ne'
    have hsq : M v / Real.sqrt (M v) = Real.sqrt (M v) := by
      rw [div_eq_iff hr, Real.mul_self_sqrt (hMp v).le]
    calc ang v ^ 2 / Real.sqrt (M v) * (|linBasis m0 temp u i v| * M v)
        = ang v ^ 2 * |linBasis m0 temp u i v| * (M v / Real.sqrt (M v)) := by ring
      _ = ang v ^ 2 * |linBasis m0 temp u i v| * Real.sqrt (M v) := by rw [hsq]
  rw [hcancel]
  calc ang v ^ 2 * |linBasis m0 temp u i v| * Real.sqrt (M v)
      ≤ ang v ^ 2 * (Ce * ang v ^ 2) * Real.sqrt (M v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd i v) (sq_nonneg _)) (Real.sqrt_nonneg _)
    _ = Ce * (Real.sqrt (M v) * ang v ^ 4) := by ring
    _ ≤ Ce * Real.sqrt K8 := mul_le_mul_of_nonneg_left hsqrt hCe.le

/-! ### Semigroup Algebraic Properties and Weak `L²` Compactness -/

end BoltzmannRelaxation
