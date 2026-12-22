import StewartEquilibrium
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Strict 1-Lipschitz Chemical Buffering Contraction, Parametric `Ka` Monotonicity & Formal `pH` Bridge

Orthogonal pure-kernel (`[propext, Classical.choice, Quot.sound]`, `0 sorry`) extension of
`StewartEquilibrium.lean` proving five structural results complementing `ExtendedTheorems.lean`:
1. `chargeResidual_strong_mono_gap`: proves `chargeResidual p θ h₂ - chargeResidual p θ h₁ > h₂ - h₁`
   for all `0 < h₁ < h₂` (derivative strictly exceeds 1 due to water autoprotolysis + carbonic/protein buffering).
2. `equilibrium_h_strict_one_lipschitz_SID`: exact chemical-buffering contraction bound
   `SID₁ ≠ SID₂ → |s₁.h - s₂.h| < |SID₁ - SID₂|` across all `StewartSixEqs` equilibria on `ℝ`.
3. `equilibrium_h_mono_Ka`: parametric uncertainty monotonicity in the effective weak-acid
   dissociation constant `Ka` (`Ka₁ ≤ Ka₂ → s₁.h ≤ s₂.h`), enabling formal 2-corner enclosures
   across experimental `pKa` uncertainty intervals.
4. `clinicalPH_strictAnti` & `clinicalPH_enclosure_iff`: formal `pH = -log₁₀([H+])` order-reversing
   bridge tying certified `[H+]` intervals directly to bedside arterial `pH` intervals.
-/

namespace StewartAcidBaseSensitivity

open StewartAcidBase

noncomputable section

/-- **Theorem 1 (Strong Slope > 1 Buffering Gap):**
For all `0 < h₁ < h₂` and `ValidInput θ`, the net-charge residual increases strictly faster than `h`:
`h₂ - h₁ < chargeResidual p θ h₂ - chargeResidual p θ h₁`. -/
theorem chargeResidual_strong_mono_gap (p : StewartParams) (θ : PlasmaInput) (hθ : ValidInput θ)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₁₂ : h₁ < h₂) :
    h₂ - h₁ < chargeResidual p θ h₂ - chargeResidual p θ h₁ := by
  obtain ⟨hP, hA⟩ := hθ
  have hKw_step : p.Kw / h₂ < p.Kw / h₁ := div_lt_div_of_pos_left p.hKw hh₁ hh₁₂
  have hKcP : 0 ≤ p.Kc * θ.PCO2 := mul_nonneg (le_of_lt p.Kc_pos) hP
  have h_hco3 : (p.Kc * θ.PCO2) / h₂ ≤ (p.Kc * θ.PCO2) / h₁ :=
    div_le_div_of_nonneg_left hKcP hh₁ (le_of_lt hh₁₂)
  have h2K3 : 0 ≤ 2 * p.K3 * p.Kc * θ.PCO2 := by
    have hK3 := p.hK3; have hKc := p.Kc_pos; positivity
  have h_sq : h₁ ^ 2 < h₂ ^ 2 := sq_lt_sq' (by linarith) hh₁₂
  have h_co3 : (2 * p.K3 * p.Kc * θ.PCO2) / (h₂ ^ 2) ≤ (2 * p.K3 * p.Kc * θ.PCO2) / (h₁ ^ 2) :=
    div_le_div_of_nonneg_left h2K3 (pow_pos hh₁ 2) (le_of_lt h_sq)
  have hKaA : 0 ≤ p.Ka * θ.Atot := mul_nonneg (le_of_lt p.hKa) hA
  have h_am : (p.Ka * θ.Atot) / (h₂ + p.Ka) ≤ (p.Ka * θ.Atot) / (h₁ + p.Ka) :=
    div_le_div_of_nonneg_left hKaA (add_pos hh₁ p.hKa) (by linarith)
  unfold chargeResidual
  linarith

/-- **Theorem 2 (Exact Strict 1-Lipschitz Chemical Buffering Contraction in `SID`):**
For any two distinct strong-ion differences `SID₁ ≠ SID₂` (fixed `PCO2 ≥ 0`, `Atot ≥ 0`),
equilibrium proton concentration `[H+]` changes strictly LESS than `|SID₁ - SID₂|`:
`|s₁.h - s₂.h| < |SID₁ - SID₂|`. -/
theorem equilibrium_h_strict_one_lipschitz_SID (p : StewartParams)
    {SID₁ SID₂ PCO2 Atot : ℝ} (hP : 0 ≤ PCO2) (hA : 0 ≤ Atot) (hne : SID₁ ≠ SID₂)
    (s₁ s₂ : StewartSpecies) (hh₁ : 0 < s₁.h) (hh₂ : 0 < s₂.h)
    (hs₁ : StewartSixEqs p { SID := SID₁, PCO2 := PCO2, Atot := Atot } s₁)
    (hs₂ : StewartSixEqs p { SID := SID₂, PCO2 := PCO2, Atot := Atot } s₂) :
    |s₁.h - s₂.h| < |SID₁ - SID₂| := by
  obtain ⟨hr₁, _⟩ := (six_eqs_iff_residual p _ s₁ hh₁).mp hs₁
  obtain ⟨hr₂, _⟩ := (six_eqs_iff_residual p _ s₂ hh₂).mp hs₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh : s₂.h < s₁.h := by
      by_contra hnl
      have hle : s₁.h ≤ s₂.h := not_lt.mp hnl
      have h_step : chargeResidual p { SID := SID₁, PCO2 := PCO2, Atot := Atot } s₁.h ≤
          chargeResidual p { SID := SID₁, PCO2 := PCO2, Atot := Atot } s₂.h := by
        rcases eq_or_lt_of_le hle with heq | hlt_h
        · rw [heq]
        · have hg := chargeResidual_strong_mono_gap p { SID := SID₁, PCO2 := PCO2, Atot := Atot } ⟨hP, hA⟩ hh₁ hlt_h
          linarith
      have h_sid : chargeResidual p { SID := SID₁, PCO2 := PCO2, Atot := Atot } s₂.h <
          chargeResidual p { SID := SID₂, PCO2 := PCO2, Atot := Atot } s₂.h := by
        unfold chargeResidual; linarith
      linarith
    have hgap := chargeResidual_strong_mono_gap p { SID := SID₁, PCO2 := PCO2, Atot := Atot } ⟨hP, hA⟩ hh₂ hh
    have hdiff : chargeResidual p { SID := SID₂, PCO2 := PCO2, Atot := Atot } s₂.h -
        chargeResidual p { SID := SID₁, PCO2 := PCO2, Atot := Atot } s₂.h = SID₂ - SID₁ := by
      unfold chargeResidual; ring
    have h_ineq : s₁.h - s₂.h < SID₂ - SID₁ := by linarith
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
    linarith
  · have hh : s₁.h < s₂.h := by
      by_contra hnl
      have hle : s₂.h ≤ s₁.h := not_lt.mp hnl
      have h_step : chargeResidual p { SID := SID₂, PCO2 := PCO2, Atot := Atot } s₂.h ≤
          chargeResidual p { SID := SID₂, PCO2 := PCO2, Atot := Atot } s₁.h := by
        rcases eq_or_lt_of_le hle with heq | hlt_h
        · rw [heq]
        · have hg := chargeResidual_strong_mono_gap p { SID := SID₂, PCO2 := PCO2, Atot := Atot } ⟨hP, hA⟩ hh₂ hlt_h
          linarith
      have h_sid : chargeResidual p { SID := SID₂, PCO2 := PCO2, Atot := Atot } s₁.h <
          chargeResidual p { SID := SID₁, PCO2 := PCO2, Atot := Atot } s₁.h := by
        unfold chargeResidual; linarith
      linarith
    have hgap := chargeResidual_strong_mono_gap p { SID := SID₂, PCO2 := PCO2, Atot := Atot } ⟨hP, hA⟩ hh₁ hh
    have hdiff : chargeResidual p { SID := SID₁, PCO2 := PCO2, Atot := Atot } s₁.h -
        chargeResidual p { SID := SID₂, PCO2 := PCO2, Atot := Atot } s₁.h = SID₁ - SID₂ := by
      unfold chargeResidual; ring
    have h_ineq : s₂.h - s₁.h < SID₁ - SID₂ := by linarith
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
    linarith

/-- **Theorem 3 (Parametric `Ka` Uncertainty Monotonicity):**
Raising the effective weak-acid dissociation constant `Ka₁ ≤ Ka₂` (holding `Kw, S_CO2, K1, K3` and
`(SID, PCO2, Atot)` fixed) increases weak-acid dissociation `[A-]` and therefore increases equilibrium
`[H+]` (`s₁.h ≤ s₂.h`), enabling exact 2-corner certification across experimental `pKa` uncertainty boxes. -/
theorem equilibrium_h_mono_Ka (p₁ p₂ : StewartParams) (θ : PlasmaInput) (hθ : ValidInput θ)
    (hKw : p₁.Kw = p₂.Kw) (hS : p₁.S_CO2 = p₂.S_CO2) (hK1 : p₁.K1 = p₂.K1) (hK3 : p₁.K3 = p₂.K3)
    (hKa : p₁.Ka ≤ p₂.Ka)
    (s₁ s₂ : StewartSpecies) (hh₁ : 0 < s₁.h) (hh₂ : 0 < s₂.h)
    (hs₁ : StewartSixEqs p₁ θ s₁) (hs₂ : StewartSixEqs p₂ θ s₂) :
    s₁.h ≤ s₂.h := by
  obtain ⟨hr₁, _⟩ := (six_eqs_iff_residual p₁ θ s₁ hh₁).mp hs₁
  obtain ⟨hr₂, _⟩ := (six_eqs_iff_residual p₂ θ s₂ hh₂).mp hs₂
  have hKc : p₁.Kc = p₂.Kc := by unfold StewartParams.Kc; rw [hK1, hS]
  have h_am_le : (p₁.Ka * θ.Atot) / (s₁.h + p₁.Ka) ≤ (p₂.Ka * θ.Atot) / (s₁.h + p₂.Ka) := by
    have hd1 : 0 < s₁.h + p₁.Ka := add_pos hh₁ p₁.hKa
    have hd2 : 0 < s₁.h + p₂.Ka := add_pos hh₁ p₂.hKa
    rw [div_le_div_iff₀ hd1 hd2]
    have hA : 0 ≤ θ.Atot := hθ.2
    have hprod : 0 ≤ (p₂.Ka - p₁.Ka) * (θ.Atot * s₁.h) :=
      mul_nonneg (by linarith) (mul_nonneg hA (le_of_lt hh₁))
    linarith
  have h_res_le : chargeResidual p₂ θ s₁.h ≤ chargeResidual p₁ θ s₁.h := by
    unfold chargeResidual
    rw [← hKw, ← hKc, ← hK3]
    linarith
  by_contra hnl
  have hlt : s₂.h < s₁.h := not_le.mp hnl
  have hgap := chargeResidual_strong_mono_gap p₂ θ hθ hh₂ hlt
  linarith

/-- Clinical arterial `pH = -log₁₀([H+]) = -ln([H+]) / ln(10)` over exact reals `ℝ`. -/
def clinicalPH (h : ℝ) : ℝ := -Real.log h / Real.log 10

/-- **Theorem 4 (Strict Antitonicity of Clinical `pH`):**
Raising `[H+]` strictly lowers arterial `pH`. -/
theorem clinicalPH_strictAnti {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hlt : h₁ < h₂) :
    clinicalPH h₂ < clinicalPH h₁ := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log h₁ < Real.log h₂ := Real.log_lt_log hh₁ hlt
  unfold clinicalPH
  exact div_lt_div_of_pos_right (neg_lt_neg hlog_lt) hlog10

/-- **Theorem 5 (Exact Clinical `pH` Interval Enclosure Bridge):**
Equivalence between certified `[H+]` enclosures `(h_lo, h_hi)` and bedside arterial `pH` enclosures
`(clinicalPH h_hi, clinicalPH h_lo)`. -/
theorem clinicalPH_enclosure_iff {h_lo h h_hi : ℝ} (hlo : 0 < h_lo) (hh : 0 < h) (hhi : 0 < h_hi) :
    (h_lo < h ∧ h < h_hi) ↔ (clinicalPH h_hi < clinicalPH h ∧ clinicalPH h < clinicalPH h_lo) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨clinicalPH_strictAnti hh h2, clinicalPH_strictAnti hlo h1⟩
  · rintro ⟨hp1, hp2⟩
    constructor
    · by_contra hnl
      rcases eq_or_lt_of_le (not_lt.mp hnl) with rfl | hgt
      · exact lt_irrefl _ hp2
      · exact lt_asymm hp2 (clinicalPH_strictAnti hh hgt)
    · by_contra hnl
      rcases eq_or_lt_of_le (not_lt.mp hnl) with rfl | hgt
      · exact lt_irrefl _ hp1
      · exact lt_asymm hp1 (clinicalPH_strictAnti hhi hgt)

end

end StewartAcidBaseSensitivity

#print axioms StewartAcidBaseSensitivity.chargeResidual_strong_mono_gap
#print axioms StewartAcidBaseSensitivity.equilibrium_h_strict_one_lipschitz_SID
#print axioms StewartAcidBaseSensitivity.equilibrium_h_mono_Ka
#print axioms StewartAcidBaseSensitivity.clinicalPH_strictAnti
#print axioms StewartAcidBaseSensitivity.clinicalPH_enclosure_iff
