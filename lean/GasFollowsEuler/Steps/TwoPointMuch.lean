-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPointMoments

public import GasFollowsEuler.Steps.TwoPointParts

import GasFollowsEuler.Steps.TwoPointMuchAux

import Mathlib.Tactic

@[expose] public section

/-!
# The pointwise bound, Case 1

Much entropy production in the units of the bulk.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open OffAux in
private lemma much_radius {c : RefList} (hc : c.Good) {ε t : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (h : ε ≤ ((2 : ℝ) ^ 400)⁻¹) (ht : 0 ≤ t) :
    radR c.b ε t ≤ slopeA ε t ^ (-(1 / 200) : ℝ) := by
  have hA := slopeA_pos hε.1 t
  have hAe := slopeA_le hε.1 t
  have hb := b_pos hc
  have hb' := b_le hc
  have h1 := (radR_bounds hb (by linarith) hε ht).2
  have h2 : slopeA ε t ^ (-c.b) ≤ slopeA ε t ^ (-(1 / 400) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hA (hAe.trans hε.2) (by linarith)
  have h3 : (2 : ℝ) ≤ slopeA ε t ^ (-(1 / 400) : ℝ) := by
    calc (2 : ℝ) = (((2 : ℝ) ^ 400)⁻¹) ^ (-(1 / 400) : ℝ) := by
          rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast (2 : ℝ) 400,
            ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hA (hAe.trans h) (by norm_num)
  have h4 : slopeA ε t ^ (-(1 / 400) : ℝ) * slopeA ε t ^ (-(1 / 400) : ℝ) = slopeA ε t ^ (-(1 / 200) : ℝ) := by
    rw [← Real.rpow_add hA]; norm_num
  have h5 : 0 < slopeA ε t ^ (-(1 / 400) : ℝ) := by positivity
  calc radR c.b ε t ≤ 2 * slopeA ε t ^ (-c.b) := h1
    _ ≤ slopeA ε t ^ (-(1 / 400) : ℝ) * slopeA ε t ^ (-(1 / 400) : ℝ) := mul_le_mul h3 h2 (by positivity) h5.le
    _ = _ := h4

set_option maxHeartbeats 1600000 in
/-- Case 1: much entropy production in the units of the bulk. The constant `κ₀` is any small number, and `δ₂` any number in `(0, 1)`. -/
theorem point_much (H : CitedInputs) {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁)
    (h₄ : IsLinSolution₂ 3 zeta₄ χ₄) :
    ∃ κ₁ ∈ Ioc (0 : ℝ) 1, ∀ κ₀ ∈ Ioc 0 κ₁, ∀ δ₂ ∈ Ioo (0 : ℝ) 1, ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ c₃ > (0 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ε ≤ ε₁ →
        ∀ rs zs bs : ℝ, ErrBounds R ε t y rs zs bs → ∀ g : Vec3 → ℝ, VelFin g → 0 < dens g → ENNReal.ofReal (radR c.b ε t ^ 16)⁻¹ < entProd (bulkScale g) →
          PointBound c₃ C κ₀ R χ₁ χ₄ δ₂ c.b ε t y rs zs bs g := by
  classical
  obtain ⟨κ₁, hκ₁, K, hK, hbox⟩ := near_box hc
  obtain ⟨Cf, hCf, hflux⟩ := flux_bound H
  obtain ⟨Ci, hCi, hint⟩ := OffAux.much_integrals
  obtain ⟨Cv, hCv, hdev⟩ := OffAux.flux_dev hc
  obtain ⟨Ca, hCa, hslope⟩ := OffAux.slope_rates hc
  obtain ⟨Cr, hCr, hrad⟩ := second_radius hc
  obtain ⟨A₀, hA₀, Cp, hCp, hpress⟩ := press_much hc.m_pos hc.one_le_B hc.one_le_C
  refine ⟨κ₁, hκ₁, fun κ₀ hκ₀ δ₂ hδ => ?_⟩
  obtain ⟨Ct, hCt, hterm⟩ := OffAux.point_terms hc h₁ h₄ hδ
  have hm := hc.m_pos
  have hcC := hc.one_le_C
  have hk₀ := hκ₀.1
  have hk₁ : κ₀ ≤ 1 := hκ₀.2.trans hκ₁.2
  have p1 : 0 < Cf := by linarith
  have p2 : 0 < Ci := by linarith
  have p3 : 0 < Cv := by linarith
  have p4 : 0 < Ca := by linarith
  have p5 : 0 < Cr := by linarith
  have p6 : 0 < Cp := by linarith
  have p7 : 0 < Ct := by linarith
  have p8 : 0 < c.C := by linarith
  have p9 : 0 < K := by linarith
  set S : ℝ := 2 * Ct * Cf * c.C * Ca + 2 * Ct * Ci * c.C ^ 2 * Ca + 2 * Ct * Ci * Cr + Ct * K ^ 2 * Cr with hS
  have hS0 : 0 < S := by positivity
  set q : ℝ := c.m / (4 * (1 + S)) with hq
  have hq0 : 0 < q := by positivity
  have hqS : (1 + S) * q = c.m / 4 := by rw [hq]; field_simp
  set C : ℝ := Cp + 2 * Ct * Cv / κ₀ + 2 * Cv / κ₀ + Cv with hC
  have c1 : 0 ≤ 2 * Ct * Cv / κ₀ := by positivity
  have c2 : 0 ≤ 2 * Cv / κ₀ := by positivity
  refine ⟨min A₀ (min ((2 : ℝ) ^ 400)⁻¹ (q ^ 4)), ⟨lt_min hA₀.1 (lt_min (by positivity) (by positivity)),
    (min_le_left _ _).trans hA₀.2⟩, c.m / 2, by positivity, C, by linarith, ?_⟩
  intro ε R t y hR hε rs zs bs hb g hg hρ hmuch hD
  have hε1 : ε ≤ A₀ := hε.trans (min_le_left _ _)
  have hε2 : ε ≤ ((2 : ℝ) ^ 400)⁻¹ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε ≤ q ^ 4 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε4 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hR.ε_pos, hR.ε_le⟩
  have hsharp : sharpProd κ₀ R χ₁ χ₄ δ₂ c.b ε t y g = entProd g := by
    unfold sharpProd
    rw [if_neg]
    rintro ⟨_, h⟩
    exact absurd h (not_le.2 hmuch)
  rw [hsharp]
  refine ⟨hD, ?_⟩
  obtain ⟨hDb, hDe⟩ := OffAux.prod_split hg hρ hD
  obtain ⟨e0, v1, v2, v3⟩ := hdev ε R t y hR g hg
  obtain ⟨i1, i2⟩ := hint g hg hρ hD
  obtain ⟨s1, -, -⟩ := hslope ε hε4 t hR.t_nonneg
  obtain ⟨r1, -, r3⟩ := hrad ε R t y hR
  obtain ⟨q1, q2⟩ := OffAux.quarter hR.ε_pos hq0 hε3
  have q3 := q2 hR.ε_le
  have hterm' := hterm ε R t y hR g hg hD
  have hr := bulkRadius_pos hg.nonneg hρ
  have hW0 : 0 < dens g ^ 2 * bulkRadius g := by positivity
  have hRc := one_le_radR (OffAux.b_pos hc) hε4 hR.t_nonneg
  have hA := slopeA_pos hR.ε_pos t
  have hAe := slopeA_le hR.ε_pos t
  have hA1 : slopeA ε t ≤ 1 := hAe.trans hR.ε_le
  have ha := hR.a_nonneg
  have haA := hR.a_le
  have hrr := R.rr_nonneg t y
  have hrs : 0 ≤ R.rs ε t y := add_nonneg hrr (mul_nonneg ha hA.le)
  have hD0 : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
  -- the bulk is bounded by the production
  have hWD : dens g ^ 2 * bulkRadius g ≤ radR c.b ε t ^ 16 * (entProd g).toReal := by
    have h1 : (radR c.b ε t ^ 16)⁻¹ ≤ (entProd (bulkScale g)).toReal := (ENNReal.ofReal_le_iff_le_toReal hDb).1 hmuch.le
    have h2 : 1 ≤ radR c.b ε t ^ 16 * (entProd (bulkScale g)).toReal := by
      have h3 : 0 < radR c.b ε t ^ 16 := by positivity
      calc (1 : ℝ) = radR c.b ε t ^ 16 * (radR c.b ε t ^ 16)⁻¹ := (mul_inv_cancel₀ h3.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 h3.le
    rw [hDe]
    calc _ = dens g ^ 2 * bulkRadius g * 1 := (mul_one _).symm
      _ ≤ dens g ^ 2 * bulkRadius g * (radR c.b ε t ^ 16 * (entProd (bulkScale g)).toReal) := mul_le_mul_of_nonneg_left h2 hW0.le
      _ = _ := by ring
  have hfl : dens g * |entFlux g| ≤ Cf * ((entProd g).toReal + dens g ^ 2 * bulkRadius g) := by
    have h1 := hflux g hg
    nth_rewrite 1 [← ENNReal.ofReal_toReal hD] at h1
    rw [← ENNReal.ofReal_add hD0 hW0.le, ← ENNReal.ofReal_mul (by linarith)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hpr : -(R.a t y * pressZ (R.τ t y) (R.ent t y) g) ≤
      slopeA ε t ^ (1 / 4 : ℝ) * (entProd g).toReal + Cp * slopeA ε t ^ (3 / 2 : ℝ) * velEnt g (R.gas t y) := by
    have h1 := hpress (R.τ t y) (R.u t y) (R.θ t y) (slopeA ε t) (R.a t y) (radR c.b ε t) hR.box_τ.1 hR.box_τ.2 hR.box_u hR.box_θ.1
      hR.box_θ.2 hA (hAe.trans hε1) ha haA hRc (much_radius hc hε4 hε2 hR.t_nonneg) g hg hρ hmuch.le
    change ENNReal.ofReal (-(R.a t y * pressZ (R.τ t y) (R.ent t y) g)) ≤ ENNReal.ofReal (slopeA ε t ^ (1 / 4 : ℝ)) * entProd g +
      ENNReal.ofReal (Cp * slopeA ε t ^ (3 / 2 : ℝ) * velEnt g (R.gas t y)) at h1
    nth_rewrite 1 [← ENNReal.ofReal_toReal hD] at h1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  -- short names
  generalize hZ : -(R.a t y * pressZ (R.τ t y) (R.ent t y) g) = Zg at hterm' hpr
  generalize hI₁ : dens g * (∫ v, OffAux.pairW ‖v - bulkCenter g‖ * g v) = I₁ at hterm' i1
  generalize hI₂ : (∫ v, |v 0 * dens g - massFlux g| * min 1 ‖v - bulkCenter g‖ * g v) = I₂ at hterm' i2
  generalize hF : dens g * |entFlux g| = F at hterm' hfl
  generalize hT : pointT R χ₁ χ₄ δ₂ c.b ε t y g = T at hterm' ⊢
  generalize hWn : dens g ^ 2 * bulkRadius g = W at hWD hfl i1 i2 hW0
  have hbs := hb.bs_nonneg
  have hE2 : 0 ≤ errTwo κ₀ R c.b ε t y bs g := by
    unfold errTwo; split_ifs
    · exact le_rfl
    · positivity
  have hzz : |R.r₀ t y| ≤ zs := hb.zs
  have hrsb : R.rs ε t y ≤ rs := hb.rs
  generalize hDn : (entProd g).toReal = D at *
  generalize hen : velEnt g (R.gas t y) = e at *
  set A := slopeA ε t with hAn
  set Rc := radR c.b ε t with hRn
  set a := R.a t y with han
  have hRc0 : 0 < Rc := by linarith
  have mono : ∀ i j : ℕ, i ≤ j → Rc ^ i ≤ Rc ^ j := fun i j h => pow_le_pow_right₀ hRc h
  have hWD' : W + D ≤ 2 * Rc ^ 16 * D := by
    have : D ≤ Rc ^ 16 * D := le_mul_of_one_le_left hD0 (one_le_pow₀ hRc)
    linarith
  have hsq : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  -- the multiples of the production
  have t1 : Ct * a * F ≤ 2 * Ct * Cf * c.C * Ca * (Real.sqrt ε * D) := by
    calc Ct * a * F ≤ Ct * (c.C * A) * (Cf * (2 * Rc ^ 24 * D)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left haA p7.le) ?_ (by rw [← hF]; positivity) (by positivity)
          refine hfl.trans (mul_le_mul_of_nonneg_left ?_ p1.le)
          have := mul_le_mul_of_nonneg_right (mono 16 24 (by norm_num)) hD0
          linarith
      _ = 2 * Ct * Cf * c.C * ((A * Rc ^ 24) * D) := by ring
      _ ≤ 2 * Ct * Cf * c.C * ((Ca * Real.sqrt ε) * D) := by gcongr
      _ = _ := by ring
  have hI₁0 : I₁ ≤ Ci * (2 * Rc ^ 16 * D) := i1.trans (mul_le_mul_of_nonneg_left hWD' p2.le)
  have hI₂0 : I₂ ≤ Ci * (2 * Rc ^ 16 * D) := i2.trans (mul_le_mul_of_nonneg_left hWD' p2.le)
  have t2 : Ct * a ^ 2 * Rc ^ 6 * I₁ ≤ 2 * Ct * Ci * c.C ^ 2 * Ca * (Real.sqrt ε * D) := by
    have h1 : a ^ 2 ≤ c.C ^ 2 * A := by
      calc a ^ 2 ≤ (c.C * A) ^ 2 := pow_le_pow_left₀ ha haA 2
        _ = c.C ^ 2 * (A * A) := by ring
        _ ≤ c.C ^ 2 * (A * 1) := by gcongr
        _ = _ := by ring
    calc Ct * a ^ 2 * Rc ^ 6 * I₁ ≤ Ct * a ^ 2 * Rc ^ 6 * (Ci * (2 * Rc ^ 16 * D)) := mul_le_mul_of_nonneg_left hI₁0 (by positivity)
      _ = 2 * Ct * Ci * a ^ 2 * Rc ^ 22 * D := by ring
      _ ≤ 2 * Ct * Ci * (c.C ^ 2 * A) * Rc ^ 24 * D := by
          have := mono 22 24 (by norm_num)
          gcongr
      _ = 2 * Ct * Ci * c.C ^ 2 * ((A * Rc ^ 24) * D) := by ring
      _ ≤ 2 * Ct * Ci * c.C ^ 2 * ((Ca * Real.sqrt ε) * D) := by gcongr
      _ = _ := by ring
  have t3 : Ct * R.rr t y * Rc ^ 4 * I₂ ≤ 2 * Ct * Ci * Cr * (Real.sqrt ε * D) := by
    calc Ct * R.rr t y * Rc ^ 4 * I₂ ≤ Ct * R.rr t y * Rc ^ 4 * (Ci * (2 * Rc ^ 16 * D)) :=
          mul_le_mul_of_nonneg_left hI₂0 (by positivity)
      _ = 2 * Ct * Ci * R.rr t y * Rc ^ 20 * D := by ring
      _ ≤ 2 * Ct * Ci * R.rr t y * Rc ^ 24 * D := by
          have := mono 20 24 (by norm_num)
          gcongr
      _ = 2 * Ct * Ci * ((R.rr t y * Rc ^ 24) * D) := by ring
      _ ≤ 2 * Ct * Ci * ((Cr * Real.sqrt ε) * D) := by gcongr
      _ = _ := by ring
  have hquart : A ^ (1 / 4 : ℝ) * D ≤ ε ^ (1 / 4 : ℝ) * D :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hA.le hAe (by norm_num)) hD0
  have hsqD : Real.sqrt ε * D ≤ ε ^ (1 / 4 : ℝ) * D := mul_le_mul_of_nonneg_right q3 hD0
  have hθD : c.m * D ≤ R.θ t y * D := mul_le_mul_of_nonneg_right hR.box_θ.1 hD0
  have hfinal : (1 + S) * (ε ^ (1 / 4 : ℝ) * D) ≤ c.m / 4 * D := by
    calc _ = ((1 + S) * ε ^ (1 / 4 : ℝ)) * D := by ring
      _ ≤ ((1 + S) * q) * D := by gcongr
      _ = _ := by rw [hqS]
  have hA32 : 0 ≤ A ^ (3 / 2 : ℝ) := by positivity
  have hsplit : S * (Real.sqrt ε * D) = 2 * Ct * Cf * c.C * Ca * (Real.sqrt ε * D) + 2 * Ct * Ci * c.C ^ 2 * Ca * (Real.sqrt ε * D) +
      2 * Ct * Ci * Cr * (Real.sqrt ε * D) + Ct * K ^ 2 * Cr * (Real.sqrt ε * D) := by rw [hS]; ring
  have hSq : S * (Real.sqrt ε * D) ≤ S * (ε ^ (1 / 4 : ℝ) * D) := mul_le_mul_of_nonneg_left hsqD hS0.le
  have hrs0 : 0 ≤ rs := hrs.trans hrsb
  have hzs0 : 0 ≤ zs := (abs_nonneg _).trans hzz
  have hE1 : errOne c.b ε t rs zs e = A ^ (3 / 2 : ℝ) * e + Rc ^ 6 * rs * e + zs * e := by unfold errOne; ring
  by_cases hn : NearWave κ₀ R t y g
  · -- near the wave
    have hn1 : e ≤ κ₀ := by rw [← hen]; exact hn
    obtain ⟨b1, b2, b3, b4, -⟩ := hbox ε R t y hR g hg (le_trans hn hκ₀.2)
    have h3 : dens g ≤ K ^ 2 * W := by
      have h4 : 1 ≤ K * dens g := by rwa [inv_le_iff_one_le_mul₀' p9] at b1
      have h5 : 1 ≤ K * bulkRadius g := by rwa [inv_le_iff_one_le_mul₀' p9] at b3
      calc dens g = dens g * (1 * 1) := by ring
        _ ≤ dens g * ((K * dens g) * (K * bulkRadius g)) := by gcongr
        _ = _ := by rw [← hWn]; ring
    have t4 : Ct * R.rs ε t y * Rc ^ 3 * dens g ≤ Ct * K ^ 2 * Cr * (Real.sqrt ε * D) := by
      calc _ ≤ Ct * R.rs ε t y * Rc ^ 3 * (K ^ 2 * (Rc ^ 16 * D)) := by
            refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left hWD (by positivity)
        _ = Ct * K ^ 2 * R.rs ε t y * Rc ^ 19 * D := by ring
        _ ≤ Ct * K ^ 2 * R.rs ε t y * Rc ^ 24 * D := by
            have := mono 19 24 (by norm_num)
            gcongr
        _ = Ct * K ^ 2 * ((R.rs ε t y * Rc ^ 24) * D) := by ring
        _ ≤ Ct * K ^ 2 * ((Cr * Real.sqrt ε) * D) := by gcongr
        _ = _ := by ring
    have hE3 : |R.r₀ t y| * Real.sqrt e ≤ errThree κ₀ R c.b ε t y g := by
      unfold errThree
      rw [if_pos hn, hen]
      have h6 := Real.sqrt_nonneg e
      have h7 : 0 ≤ (a ^ 2 * Rc ^ 6 + R.rs ε t y) * Real.sqrt e := by positivity
      have h8 : 0 ≤ a ^ 3 * Rc ^ 12 + R.rs ε t y ^ 2 * Rc ^ 6 + R.rs ε t y * a * Rc ^ 3 + A ^ 2 * (a + R.rs ε t y) := by positivity
      calc |R.r₀ t y| * Real.sqrt e ≤ |R.r₀ t y| * Real.sqrt e + ((a ^ 2 * Rc ^ 6 + R.rs ε t y) * Real.sqrt e +
            (a ^ 3 * Rc ^ 12 + R.rs ε t y ^ 2 * Rc ^ 6 + R.rs ε t y * a * Rc ^ 3 + A ^ 2 * (a + R.rs ε t y))) := by linarith
        _ = _ := by ring
    have t5 : |massFlux g - dens g * R.u t y| * |R.r₀ t y| ≤ Cv * errThree κ₀ R c.b ε t y g := by
      calc _ ≤ (Cv * Real.sqrt e) * |R.r₀ t y| := mul_le_mul_of_nonneg_right (v3 (hn1.trans hk₁)) (abs_nonneg _)
        _ = Cv * (|R.r₀ t y| * Real.sqrt e) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hE3 p3.le
    have hE30 : 0 ≤ errThree κ₀ R c.b ε t y g := (by positivity : (0 : ℝ) ≤ |R.r₀ t y| * Real.sqrt e).trans hE3
    have hE10 : 0 ≤ errOne c.b ε t rs zs e := by rw [hE1]; positivity
    have f1 : Cp * A ^ (3 / 2 : ℝ) * e ≤ C * errOne c.b ε t rs zs e := by
      have h1 : A ^ (3 / 2 : ℝ) * e ≤ errOne c.b ε t rs zs e := by
        rw [hE1]
        have : 0 ≤ Rc ^ 6 * rs * e := by positivity
        have : 0 ≤ zs * e := by positivity
        linarith
      calc _ = Cp * (A ^ (3 / 2 : ℝ) * e) := by ring
        _ ≤ C * errOne c.b ε t rs zs e := mul_le_mul (by linarith) h1 (by positivity) (by linarith)
    have f2 : Cv * errThree κ₀ R c.b ε t y g ≤ C * errThree κ₀ R c.b ε t y g := mul_le_mul_of_nonneg_right (by linarith) hE30
    have f3 : 0 ≤ C * errTwo κ₀ R c.b ε t y bs g := mul_nonneg (by linarith) hE2
    linarith only [hterm', hpr, t1, t2, t3, t4, t5, hquart, hsqD, hθD, hfinal, hsplit, hSq, f1, f2, f3]
  · -- not near the wave
    have hn1 : κ₀ < e := by rw [← hen]; exact not_le.1 hn
    have h1e : 1 + e ≤ 2 / κ₀ * e := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk₀]
      nlinarith
    have t4 : Ct * R.rs ε t y * Rc ^ 3 * dens g ≤ 2 * Ct * Cv / κ₀ * (Rc ^ 6 * rs * e) := by
      calc _ ≤ Ct * rs * Rc ^ 6 * (Cv * (2 / κ₀ * e)) := by
            have h1 := mono 3 6 (by norm_num)
            have h2 : dens g ≤ Cv * (2 / κ₀ * e) := v1.trans (mul_le_mul_of_nonneg_left h1e p3.le)
            gcongr
        _ = _ := by ring
    have t5 : |massFlux g - dens g * R.u t y| * |R.r₀ t y| ≤ 2 * Cv / κ₀ * (zs * e) := by
      calc _ ≤ (Cv * (2 / κ₀ * e)) * zs := by
            refine mul_le_mul (v2.trans (mul_le_mul_of_nonneg_left h1e p3.le)) hzz (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hE30 : errThree κ₀ R c.b ε t y g = 0 := by unfold errThree; rw [if_neg hn]
    have g1 : 0 ≤ A ^ (3 / 2 : ℝ) * e := by positivity
    have g2 : 0 ≤ Rc ^ 6 * rs * e := by positivity
    have g3 : 0 ≤ zs * e := by positivity
    have f1 : Cp * A ^ (3 / 2 : ℝ) * e ≤ C * (A ^ (3 / 2 : ℝ) * e) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) g1
    have f2 : 2 * Ct * Cv / κ₀ * (Rc ^ 6 * rs * e) ≤ C * (Rc ^ 6 * rs * e) := mul_le_mul_of_nonneg_right (by linarith) g2
    have f4 : 2 * Cv / κ₀ * (zs * e) ≤ C * (zs * e) := mul_le_mul_of_nonneg_right (by linarith) g3
    have f3 : 0 ≤ C * errTwo κ₀ R c.b ε t y bs g := mul_nonneg (by linarith) hE2
    have t6 : 0 ≤ Ct * K ^ 2 * Cr * (Real.sqrt ε * D) := by positivity
    rw [hE1, hE30]
    linarith only [hterm', hpr, t1, t2, t3, t4, t5, t6, hquart, hsqD, hθD, hfinal, hsplit, hSq, f1, f2, f3, f4]

end GasFollowsEuler
