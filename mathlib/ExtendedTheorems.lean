import StewartEquilibrium
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Strict Comparative Statics, Henderson–Hasselbalch Identity, and Two-Buffer Figge–Fencl Extension

Extends `StewartEquilibrium.lean` without modifying the verified core module:
1. Strict equilibrium `[H+]` comparative statics (`equilibrium_h_strictAnti_SID`,
   `equilibrium_h_strictMono_PCO2`, `equilibrium_h_strictMono_Atot`).
2. Exact CO2/bicarbonate mass-action ratio (`henderson_hasselbalch_ratio`).
3. Two-buffer (albumin `Atot` + inorganic phosphate `Ptot`) Figge–Fencl model with universal
   strict monotonicity, uniqueness, and unconditional global existence (`twoBuffer_global_exists_unique`).
-/

namespace StewartAcidBaseExtension

open StewartAcidBase

noncomputable section

theorem equilibrium_h_strictAnti_SID (p : StewartParams)
    {SID₁ SID₂ PCO2 Atot : ℝ} (hP : 0 ≤ PCO2) (hA : 0 ≤ Atot) (hSID : SID₁ < SID₂)
    (s₁ s₂ : StewartSpecies) (hh₁ : 0 < s₁.h) (hh₂ : 0 < s₂.h)
    (hs₁ : StewartSixEqs p { SID := SID₁, PCO2 := PCO2, Atot := Atot } s₁)
    (hs₂ : StewartSixEqs p { SID := SID₂, PCO2 := PCO2, Atot := Atot } s₂) :
    s₂.h < s₁.h := by
  obtain ⟨hr₁, _⟩ := (six_eqs_iff_residual p _ s₁ hh₁).mp hs₁
  obtain ⟨hr₂, _⟩ := (six_eqs_iff_residual p _ s₂ hh₂).mp hs₂
  have h_sid : chargeResidual p { SID := SID₁, PCO2 := PCO2, Atot := Atot } s₁.h <
      chargeResidual p { SID := SID₂, PCO2 := PCO2, Atot := Atot } s₁.h := by
    unfold chargeResidual; linarith
  by_contra hnl
  have hle : s₁.h ≤ s₂.h := not_lt.mp hnl
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hr₁ h_sid; linarith
  · have hmono := chargeResidual_strictMono p { SID := SID₂, PCO2 := PCO2, Atot := Atot } ⟨hP, hA⟩ hh₁ hlt
    linarith

theorem equilibrium_h_strictMono_PCO2 (p : StewartParams)
    {SID PCO2₁ PCO2₂ Atot : ℝ} (hP₁ : 0 ≤ PCO2₁) (hP : PCO2₁ < PCO2₂) (hA : 0 ≤ Atot)
    (s₁ s₂ : StewartSpecies) (hh₁ : 0 < s₁.h) (hh₂ : 0 < s₂.h)
    (hs₁ : StewartSixEqs p { SID := SID, PCO2 := PCO2₁, Atot := Atot } s₁)
    (hs₂ : StewartSixEqs p { SID := SID, PCO2 := PCO2₂, Atot := Atot } s₂) :
    s₁.h < s₂.h := by
  obtain ⟨hr₁, _⟩ := (six_eqs_iff_residual p _ s₁ hh₁).mp hs₁
  obtain ⟨hr₂, _⟩ := (six_eqs_iff_residual p _ s₂ hh₂).mp hs₂
  have hP₂ : 0 ≤ PCO2₂ := le_trans hP₁ (le_of_lt hP)
  have ht1 : (p.Kc * PCO2₁) / s₁.h < (p.Kc * PCO2₂) / s₁.h :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hP p.Kc_pos) hh₁
  have ht2 : (2 * p.K3 * p.Kc * PCO2₁) / (s₁.h ^ 2) ≤ (2 * p.K3 * p.Kc * PCO2₂) / (s₁.h ^ 2) := by
    have hc : 0 ≤ 2 * p.K3 * p.Kc := by
      have hK3 := p.hK3; have hKc := p.Kc_pos; positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt hP) hc) (le_of_lt (pow_pos hh₁ 2))
  have h_pco2 : chargeResidual p { SID := SID, PCO2 := PCO2₂, Atot := Atot } s₁.h <
      chargeResidual p { SID := SID, PCO2 := PCO2₁, Atot := Atot } s₁.h := by
    unfold chargeResidual; linarith
  by_contra hnl
  have hle : s₂.h ≤ s₁.h := not_lt.mp hnl
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hr₂; linarith
  · have hmono := chargeResidual_strictMono p { SID := SID, PCO2 := PCO2₂, Atot := Atot } ⟨hP₂, hA⟩ hh₂ hlt
    linarith

theorem equilibrium_h_strictMono_Atot (p : StewartParams)
    {SID PCO2 Atot₁ Atot₂ : ℝ} (hP : 0 ≤ PCO2) (hA₁ : 0 ≤ Atot₁) (hA : Atot₁ < Atot₂)
    (s₁ s₂ : StewartSpecies) (hh₁ : 0 < s₁.h) (hh₂ : 0 < s₂.h)
    (hs₁ : StewartSixEqs p { SID := SID, PCO2 := PCO2, Atot := Atot₁ } s₁)
    (hs₂ : StewartSixEqs p { SID := SID, PCO2 := PCO2, Atot := Atot₂ } s₂) :
    s₁.h < s₂.h := by
  obtain ⟨hr₁, _⟩ := (six_eqs_iff_residual p _ s₁ hh₁).mp hs₁
  obtain ⟨hr₂, _⟩ := (six_eqs_iff_residual p _ s₂ hh₂).mp hs₂
  have hA₂ : 0 ≤ Atot₂ := le_trans hA₁ (le_of_lt hA)
  have ht : (p.Ka * Atot₁) / (s₁.h + p.Ka) < (p.Ka * Atot₂) / (s₁.h + p.Ka) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hA p.hKa) (add_pos hh₁ p.hKa)
  have h_atot : chargeResidual p { SID := SID, PCO2 := PCO2, Atot := Atot₂ } s₁.h <
      chargeResidual p { SID := SID, PCO2 := PCO2, Atot := Atot₁ } s₁.h := by
    unfold chargeResidual; linarith
  by_contra hnl
  have hle : s₂.h ≤ s₁.h := not_lt.mp hnl
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hr₂; linarith
  · have hmono := chargeResidual_strictMono p { SID := SID, PCO2 := PCO2, Atot := Atot₂ } ⟨hP, hA₂⟩ hh₂ hlt
    linarith

theorem henderson_hasselbalch_ratio (p : StewartParams) (θ : PlasmaInput)
    (s : StewartSpecies) (hh : 0 < s.h) (hP : 0 < θ.PCO2)
    (hs : StewartSixEqs p θ s) :
    dissolvedCO2 p θ.PCO2 ≠ 0 ∧ s.hco3 / dissolvedCO2 p θ.PCO2 = p.K1 / s.h := by
  have hd_pos : 0 < dissolvedCO2 p θ.PCO2 := mul_pos p.hS hP
  have h_eq : s.h * s.hco3 = p.K1 * dissolvedCO2 p θ.PCO2 := hs.2.1
  refine ⟨ne_of_gt hd_pos, ?_⟩
  rw [div_eq_div_iff (ne_of_gt hd_pos) (ne_of_gt hh)]
  linarith

structure TwoBufferParams where
  base : StewartParams
  Kp : ℝ
  hKp : 0 < Kp

def humanPlasmaTwoBuffer37C : TwoBufferParams where
  base := humanPlasma37C
  Kp := 1 / (10 ^ 7)
  hKp := by norm_num

structure TwoBufferInput where
  base : PlasmaInput
  Ptot : ℝ

def ValidTwoBufferInput (θ : TwoBufferInput) : Prop :=
  ValidInput θ.base ∧ 0 ≤ θ.Ptot

noncomputable def chargeResidualTwoBuffer (p : TwoBufferParams) (θ : TwoBufferInput) (h : ℝ) : ℝ :=
  chargeResidual p.base θ.base h - θ.Ptot - (p.Kp * θ.Ptot) / (h + p.Kp)

theorem twoBuffer_reduces_to_single_at_zero_phos (p : TwoBufferParams) (θ : PlasmaInput) (h : ℝ) :
    chargeResidualTwoBuffer p { base := θ, Ptot := 0 } h = chargeResidual p.base θ h := by
  simp [chargeResidualTwoBuffer]

theorem chargeResidualTwoBuffer_strictMono (p : TwoBufferParams) (θ : TwoBufferInput)
    (hθ : ValidTwoBufferInput θ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₁₂ : h₁ < h₂) :
    chargeResidualTwoBuffer p θ h₁ < chargeResidualTwoBuffer p θ h₂ := by
  have h1 := chargeResidual_strictMono p.base θ.base hθ.1 hh₁ hh₁₂
  have hKpP_nonneg : 0 ≤ p.Kp * θ.Ptot := mul_nonneg (le_of_lt p.hKp) hθ.2
  have h2 : (p.Kp * θ.Ptot) / (h₂ + p.Kp) ≤ (p.Kp * θ.Ptot) / (h₁ + p.Kp) :=
    div_le_div_of_nonneg_left hKpP_nonneg (add_pos hh₁ p.hKp) (by linarith)
  unfold chargeResidualTwoBuffer
  linarith

theorem chargeResidualTwoBuffer_root_unique (p : TwoBufferParams) (θ : TwoBufferInput)
    (hθ : ValidTwoBufferInput θ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hr₁ : chargeResidualTwoBuffer p θ h₁ = 0) (hr₂ : chargeResidualTwoBuffer p θ h₂ = 0) :
    h₁ = h₂ := by
  rcases lt_trichotomy h₁ h₂ with hlt | heq | hgt
  · have := chargeResidualTwoBuffer_strictMono p θ hθ hh₁ hlt; linarith
  · exact heq
  · have := chargeResidualTwoBuffer_strictMono p θ hθ hh₂ hgt; linarith

theorem chargeResidualTwoBuffer_continuousOn (p : TwoBufferParams) (θ : TwoBufferInput)
    {h_lo h_hi : ℝ} (hlo : 0 < h_lo) :
    ContinuousOn (chargeResidualTwoBuffer p θ) (Set.Icc h_lo h_hi) := by
  unfold chargeResidualTwoBuffer
  have c_base := chargeResidual_continuousOn p.base θ.base (h_hi := h_hi) hlo
  have hkp_ne : ∀ x ∈ Set.Icc h_lo h_hi, x + p.Kp ≠ 0 := fun x hx =>
    ne_of_gt (add_pos (lt_of_lt_of_le hlo hx.1) p.hKp)
  have c_add_kp : ContinuousOn (fun x : ℝ => x + p.Kp) (Set.Icc h_lo h_hi) :=
    continuousOn_id.add continuousOn_const
  have c_phos : ContinuousOn (fun x : ℝ => (p.Kp * θ.Ptot) / (x + p.Kp)) (Set.Icc h_lo h_hi) :=
    continuousOn_const.div c_add_kp hkp_ne
  exact (c_base.sub continuousOn_const).sub c_phos

theorem twoBuffer_global_exists_unique (p : TwoBufferParams) (θ : TwoBufferInput)
    (hθ : ValidTwoBufferInput θ) :
    ∃! h : ℝ, 0 < h ∧ chargeResidualTwoBuffer p θ h = 0 := by
  have hP := hθ.1.1
  have hA := hθ.1.2
  have hPt := hθ.2
  let M : ℝ := |θ.base.SID| + θ.Ptot + 2
  have hM_pos : 0 < M := by positivity
  let h_lo : ℝ := min (1 / 2) (p.base.Kw / M)
  have hh_lo_pos : 0 < h_lo := lt_min (by norm_num) (div_pos p.base.hKw hM_pos)
  have hh_lo_half : h_lo ≤ 1 / 2 := min_le_left _ _
  have hh_lo_kw : h_lo ≤ p.base.Kw / M := min_le_right _ _
  let h_hi : ℝ := |θ.base.SID| + 1 + p.base.Kw + p.base.Kc * θ.base.PCO2 +
    2 * p.base.K3 * p.base.Kc * θ.base.PCO2 + θ.base.Atot + 2 * θ.Ptot
  have hKcP : 0 ≤ p.base.Kc * θ.base.PCO2 := mul_nonneg (le_of_lt p.base.Kc_pos) hP
  have h2K3P : 0 ≤ 2 * p.base.K3 * p.base.Kc * θ.base.PCO2 := by
    have hK3 := p.base.hK3; have hKc := p.base.Kc_pos; positivity
  have hh_hi_ge_one : 1 ≤ h_hi := by
    have hKw := p.base.hKw; have habs : 0 ≤ |θ.base.SID| := abs_nonneg θ.base.SID
    dsimp [h_hi]; linarith
  have hlt : h_lo < h_hi := by linarith
  have h_neg : chargeResidualTwoBuffer p θ h_lo < 0 := by
    have h_kw_ge : M ≤ p.base.Kw / h_lo := (le_div_iff₀ hh_lo_pos).mpr (by
      have := (le_div_iff₀ hM_pos).mp hh_lo_kw; linarith)
    have ht1 : 0 ≤ (p.base.Kc * θ.base.PCO2) / h_lo := div_nonneg hKcP (le_of_lt hh_lo_pos)
    have ht2 : 0 ≤ (2 * p.base.K3 * p.base.Kc * θ.base.PCO2) / (h_lo ^ 2) :=
      div_nonneg h2K3P (le_of_lt (pow_pos hh_lo_pos 2))
    have ht3 : 0 ≤ (p.base.Ka * θ.base.Atot) / (h_lo + p.base.Ka) :=
      div_nonneg (mul_nonneg (le_of_lt p.base.hKa) hA) (le_of_lt (add_pos hh_lo_pos p.base.hKa))
    have ht4 : 0 ≤ (p.Kp * θ.Ptot) / (h_lo + p.Kp) :=
      div_nonneg (mul_nonneg (le_of_lt p.hKp) hPt) (le_of_lt (add_pos hh_lo_pos p.hKp))
    have h_sid_le : θ.base.SID ≤ |θ.base.SID| := le_abs_self θ.base.SID
    unfold chargeResidualTwoBuffer chargeResidual
    dsimp [M] at h_kw_ge
    linarith
  have h_pos : 0 < chargeResidualTwoBuffer p θ h_hi := by
    have hh_hi_pos : 0 < h_hi := by linarith
    have hh_hi_sq : 1 ≤ h_hi ^ 2 := by nlinarith
    have ub1 : p.base.Kw / h_hi ≤ p.base.Kw := div_le_self (le_of_lt p.base.hKw) hh_hi_ge_one
    have ub2 : (p.base.Kc * θ.base.PCO2) / h_hi ≤ p.base.Kc * θ.base.PCO2 :=
      div_le_self hKcP hh_hi_ge_one
    have ub3 : (2 * p.base.K3 * p.base.Kc * θ.base.PCO2) / (h_hi ^ 2) ≤
        2 * p.base.K3 * p.base.Kc * θ.base.PCO2 := div_le_self h2K3P hh_hi_sq
    have ub4 : (p.base.Ka * θ.base.Atot) / (h_hi + p.base.Ka) ≤ θ.base.Atot := by
      rw [div_le_iff₀ (add_pos hh_hi_pos p.base.hKa)]
      nlinarith [hh_hi_pos, hA]
    have ub5 : (p.Kp * θ.Ptot) / (h_hi + p.Kp) ≤ θ.Ptot := by
      rw [div_le_iff₀ (add_pos hh_hi_pos p.hKp)]
      nlinarith [hh_hi_pos, hPt]
    have h_sid_ge : -|θ.base.SID| ≤ θ.base.SID := neg_abs_le θ.base.SID
    unfold chargeResidualTwoBuffer chargeResidual
    dsimp [h_hi]
    linarith
  have h_cont := chargeResidualTwoBuffer_continuousOn p θ (h_hi := h_hi) hh_lo_pos
  have h_zero_mem : (0 : ℝ) ∈ Set.Icc (chargeResidualTwoBuffer p θ h_lo) (chargeResidualTwoBuffer p θ h_hi) :=
    ⟨le_of_lt h_neg, le_of_lt h_pos⟩
  obtain ⟨h_star, h_mem, h_eq⟩ := intermediate_value_Icc (le_of_lt hlt) h_cont h_zero_mem
  have hh_star_pos : 0 < h_star := lt_of_lt_of_le hh_lo_pos h_mem.1
  refine ⟨h_star, ⟨hh_star_pos, h_eq⟩, ?_⟩
  rintro h' ⟨hh'_pos, hr'⟩
  exact chargeResidualTwoBuffer_root_unique p θ hθ hh'_pos hh_star_pos hr' h_eq

end

end StewartAcidBaseExtension

#print axioms StewartAcidBaseExtension.equilibrium_h_strictAnti_SID
#print axioms StewartAcidBaseExtension.equilibrium_h_strictMono_PCO2
#print axioms StewartAcidBaseExtension.equilibrium_h_strictMono_Atot
#print axioms StewartAcidBaseExtension.henderson_hasselbalch_ratio
#print axioms StewartAcidBaseExtension.twoBuffer_reduces_to_single_at_zero_phos
#print axioms StewartAcidBaseExtension.chargeResidualTwoBuffer_strictMono
#print axioms StewartAcidBaseExtension.twoBuffer_global_exists_unique
