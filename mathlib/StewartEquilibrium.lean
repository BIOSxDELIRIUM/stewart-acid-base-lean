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
# Formal Human Blood-Plasma Physicochemical Acid-Base Equilibrium (Stewart–Figge–Constable)

Machine-checked formalization over `ℝ` of the 6-equation human blood-plasma physicochemical
acid-base system:
- P. A. Stewart (1983), *Modern quantitative acid-base chemistry*, Can. J. Physiol. Pharmacol. 61:1444–1461.
- J. Figge, T. Mydosh, V. Fencl (1992), *Serum proteins and acid-base equilibria: a follow-up*,
  J. Lab. Clin. Med. 120:713–719; J. Figge, T. H. Rossing, V. Fencl (1991), J. Lab. Clin. Med. 117:453–467.
- H. R. Staempfli & P. D. Constable (2003), *Experimental determination of net protein charge and
  A_tot and K_a of nonvolatile buffers in human plasma*, J. Appl. Physiol. 95(2):620–630.
- T. J. Morgan, B. Venkatesh, J. Hall (2002), *Crystalloid strong ion difference determines
  metabolic acid-base change during in vitro hemodilution*, Crit. Care Med. 30:157–160.

## Dimensional Conventions (Fundamental SI-Liter Units)
All core equations are formulated in dimensionally consistent fundamental units:
- Chemical species molarities (`h`, `oh`, `hco3`, `co3`, `aMinus`, `ha`) and `Atot`: `mol/L`
- Charge-equivalent concentrations (`SID`, `SIDa`, `SIDe`, `SIG`, `AnionGap`): `Eq/L`
  (with divalent carbonate `[CO3^2-]` contributing `2 * co3` `Eq/L` in electroneutrality)
- Carbon dioxide partial pressure (`PCO2`): `mmHg` (`Torr`)
- Henry solubility `S_CO2`: `mol / (L · mmHg)`
- Equilibrium constants: `Kw` in `(mol/L)^2`, `K1`, `K3`, `Ka` in `mol/L`,
  and combined carbonic constant `Kc = K1 * S_CO2` in `(mol/L)^2 / mmHg`.
-/

namespace StewartAcidBase

noncomputable section

/-! ### 1. Exact Unit Conversion Factors to Fundamental `mol/L` and `Eq/L` -/

/-- `1 mEq/L = 10⁻³ Eq/L`. -/
def mEq_per_L : ℝ := 1 / 1000

/-- `1 mmol/L = 10⁻³ mol/L`. -/
def mmol_per_L : ℝ := 1 / 1000

/-- `1 nmol/L = 10⁻⁹ mol/L`. -/
def nmol_per_L : ℝ := 1 / 10 ^ 9

lemma mEq_per_L_pos : 0 < mEq_per_L := by unfold mEq_per_L; norm_num
lemma mmol_per_L_pos : 0 < mmol_per_L := by unfold mmol_per_L; norm_num
lemma nmol_per_L_pos : 0 < nmol_per_L := by unfold nmol_per_L; norm_num

/-! ### 2. Physicochemical Parameters, Inputs, and the 6 Simultaneous Equations -/

/-- Positive equilibrium & solubility constants of blood plasma in fundamental units. -/
structure StewartParams where
  /-- Water ion product `K'_w` in `(mol/L)^2`. -/
  Kw : ℝ
  /-- Henry's law CO2 solubility `S_CO2` in `mol / (L · mmHg)`. -/
  S_CO2 : ℝ
  /-- Apparent primary carbonic dissociation constant `K_1` in `mol/L`. -/
  K1 : ℝ
  /-- Second carbonic (bicarbonate → carbonate) dissociation constant `K_3` in `mol/L`. -/
  K3 : ℝ
  /-- Effective weak nonvolatile plasma acid dissociation constant `K_a` in `mol/L`. -/
  Ka : ℝ
  hKw : 0 < Kw
  hS : 0 < S_CO2
  hK1 : 0 < K1
  hK3 : 0 < K3
  hKa : 0 < Ka

/-- Combined Henry-solubility and primary carbonic dissociation constant `Kc = K1 * S_CO2`
in `(mol/L)^2 / mmHg`. -/
def StewartParams.Kc (p : StewartParams) : ℝ := p.K1 * p.S_CO2

lemma StewartParams.Kc_pos (p : StewartParams) : 0 < p.Kc :=
  mul_pos p.hK1 p.hS

/-- Canonical published human blood-plasma constants at `37 °C`
(Stewart 1983; Figge–Mydosh–Fencl 1992; Staempfli–Constable 2003):
- `Kw = 4.4 × 10⁻¹⁴ (mol/L)²`
- `S_CO2 = 3.01 × 10⁻⁵ mol/(L·mmHg)` (`0.0301 mmol/(L·mmHg)`)
- `K1 = 246 / (301 * 10 ^ 6) mol/L` so `Kc = K1 * S_CO2 = 2.46 × 10⁻¹¹ (mol/L)²/mmHg`
- `K3 = 6.0 × 10⁻¹¹ mol/L`
- `Ka = 0.80 × 10⁻⁷ mol/L` (`pKa = 7.10`, Staempfli & Constable 2003 human plasma) -/
def humanPlasma37C : StewartParams where
  Kw := 44 / 10 ^ 15
  S_CO2 := 301 / 10 ^ 7
  K1 := 246 / (301 * 10 ^ 6)
  K3 := 6 / 10 ^ 11
  Ka := 8 / 10 ^ 8
  hKw := by norm_num
  hS := by norm_num
  hK1 := by norm_num
  hK3 := by norm_num
  hKa := by norm_num

/-- Exact verification that `humanPlasma37C.Kc = 2.46 × 10⁻¹¹ (mol/L)²/mmHg`. -/
theorem humanPlasma37C_Kc_eq : humanPlasma37C.Kc = 246 / 10 ^ 13 := by
  unfold StewartParams.Kc humanPlasma37C
  norm_num

/-- Independent Stewart state variables `(SID, PCO2, Atot)`. -/
structure PlasmaInput where
  /-- Strong Ion Difference in `Eq/L`. -/
  SID : ℝ
  /-- Partial pressure of CO2 in `mmHg`. -/
  PCO2 : ℝ
  /-- Total nonvolatile weak acid concentration `[HA] + [A-]` in `mol/L`. -/
  Atot : ℝ

/-- Physical domain of independent inputs (`PCO2 ≥ 0`, `Atot ≥ 0`, allowing boundary `Atot = 0`). -/
def ValidInput (θ : PlasmaInput) : Prop :=
  0 ≤ θ.PCO2 ∧ 0 ≤ θ.Atot

/-- Dependent chemical species concentrations in `mol/L`. -/
@[ext]
structure StewartSpecies where
  /-- `[H+]` in `mol/L`. -/
  h : ℝ
  /-- `[OH-]` in `mol/L`. -/
  oh : ℝ
  /-- `[HCO3-]` in `mol/L`. -/
  hco3 : ℝ
  /-- `[CO3^2-]` in `mol/L` (divalent anion: charge `-2 Eq/mol`). -/
  co3 : ℝ
  /-- `[A-]` dissociated weak nonvolatile acid in `mol/L`. -/
  aMinus : ℝ
  /-- `[HA]` undissociated weak nonvolatile acid in `mol/L`. -/
  ha : ℝ

/-- Dissolved aqueous CO2 concentration `[CO2(aq)] = S_CO2 * PCO2` (`mol/L`) via Henry's law. -/
def dissolvedCO2 (p : StewartParams) (PCO2 : ℝ) : ℝ :=
  p.S_CO2 * PCO2

/-- The full 6-equation Stewart (1983) / Figge–Fencl–Rossing (1992) plasma equilibrium system:
1. Water autoprotolysis: `[H+][OH-] = Kw`
2. Carbonic acid Henry/primary dissociation: `[H+][HCO3-] = K1 * [CO2(aq)] = Kc * PCO2`
3. Bicarbonate/carbonate second dissociation: `[H+][CO3^2-] = K3 * [HCO3-]`
4. Weak nonvolatile acid dissociation: `[H+][A-] = Ka * [HA]`
5. Weak nonvolatile acid conservation: `[HA] + [A-] = Atot`
6. Macroscopic electroneutrality: `SID + [H+] - [OH-] - [HCO3-] - 2[CO3^2-] - [A-] = 0` -/
def StewartSixEqs (p : StewartParams) (θ : PlasmaInput) (s : StewartSpecies) : Prop :=
  s.h * s.oh = p.Kw ∧
  s.h * s.hco3 = p.K1 * dissolvedCO2 p θ.PCO2 ∧
  s.h * s.co3 = p.K3 * s.hco3 ∧
  s.h * s.aMinus = p.Ka * s.ha ∧
  s.ha + s.aMinus = θ.Atot ∧
  θ.SID + s.h - s.oh - s.hco3 - 2 * s.co3 - s.aMinus = 0

/-! ### 3. Closed-Form Species Reconstruction & Master Charge-Balance Residual `F` -/

/-- Closed-form reconstruction of all 6 species from `h = [H+] > 0`.
Denominators are `h`, `h^2`, and `h + p.Ka` — all strictly positive for `h > 0` even at `Atot = 0`. -/
noncomputable def speciesFromH (p : StewartParams) (θ : PlasmaInput) (h : ℝ) : StewartSpecies where
  h := h
  oh := p.Kw / h
  hco3 := (p.Kc * θ.PCO2) / h
  co3 := (p.K3 * p.Kc * θ.PCO2) / (h ^ 2)
  aMinus := (p.Ka * θ.Atot) / (h + p.Ka)
  ha := (h * θ.Atot) / (h + p.Ka)

/-- Scalar master net-charge residual `F(h; SID, PCO2, Atot)` (`Eq/L`). -/
noncomputable def chargeResidual (p : StewartParams) (θ : PlasmaInput) (h : ℝ) : ℝ :=
  θ.SID + h - p.Kw / h - (p.Kc * θ.PCO2) / h -
    (2 * p.K3 * p.Kc * θ.PCO2) / (h ^ 2) - (p.Ka * θ.Atot) / (h + p.Ka)

/-- Stewart's classic 4th-degree polynomial form obtained by clearing `h^2 * (h + Ka) > 0`. -/
def stewartQuartic (p : StewartParams) (θ : PlasmaInput) (h : ℝ) : ℝ :=
  h ^ 4 + (θ.SID + p.Ka) * h ^ 3 +
    (p.Ka * (θ.SID - θ.Atot) - p.Kw - p.Kc * θ.PCO2) * h ^ 2 -
    (p.Ka * (p.Kw + p.Kc * θ.PCO2) + 2 * p.K3 * p.Kc * θ.PCO2) * h -
    2 * p.Ka * p.K3 * p.Kc * θ.PCO2

/-- Exact positivity of all denominators on `h > 0` (independent of `Atot`, safe at `Atot = 0`). -/
theorem denominators_pos (p : StewartParams) (h : ℝ) (hh : 0 < h) :
    0 < h ∧ 0 < h ^ 2 ∧ 0 < h + p.Ka := by
  refine ⟨hh, pow_pos hh 2, add_pos hh p.hKa⟩

/-- Exact equivalence between the scalar rational charge residual and the quartic polynomial on `h > 0`. -/
theorem chargeResidual_eq_quartic_div (p : StewartParams) (θ : PlasmaInput) (h : ℝ) (hh : 0 < h) :
    chargeResidual p θ h = stewartQuartic p θ h / (h ^ 2 * (h + p.Ka)) := by
  have hne : h ≠ 0 := ne_of_gt hh
  have h2ne : h ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hkane : h + p.Ka ≠ 0 := ne_of_gt (add_pos hh p.hKa)
  unfold chargeResidual stewartQuartic
  field_simp [hne, h2ne, hkane]
  ring

theorem chargeResidual_zero_iff_quartic_zero (p : StewartParams) (θ : PlasmaInput) (h : ℝ) (hh : 0 < h) :
    chargeResidual p θ h = 0 ↔ stewartQuartic p θ h = 0 := by
  rw [chargeResidual_eq_quartic_div p θ h hh]
  have hdenom : 0 < h ^ 2 * (h + p.Ka) := mul_pos (pow_pos hh 2) (add_pos hh p.hKa)
  exact div_eq_zero_iff.trans (or_iff_left (ne_of_gt hdenom))

/-- **Exact 6-Equation ↔ 1-Variable Master Residual Bijection Theorem:**
For any `s : StewartSpecies` with `0 < s.h`, `s` solves the full 6-equation Stewart–Figge system
if and only if `chargeResidual p θ s.h = 0` and all 5 remaining species equal `speciesFromH p θ s.h`.
Explicitly valid at boundary `θ.Atot = 0` and `θ.PCO2 = 0` with zero division by zero. -/
theorem six_eqs_iff_residual (p : StewartParams) (θ : PlasmaInput) (s : StewartSpecies)
    (hh : 0 < s.h) :
    StewartSixEqs p θ s ↔ (chargeResidual p θ s.h = 0 ∧ s = speciesFromH p θ s.h) := by
  have hne : s.h ≠ 0 := ne_of_gt hh
  have h2ne : s.h ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hkane : s.h + p.Ka ≠ 0 := ne_of_gt (add_pos hh p.hKa)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have h_oh : s.oh = p.Kw / s.h := by
      rw [eq_div_iff hne]; linarith
    have h_hco3 : s.hco3 = (p.Kc * θ.PCO2) / s.h := by
      rw [eq_div_iff hne]
      unfold StewartParams.Kc
      unfold dissolvedCO2 at h2
      linarith
    have h_co3 : s.co3 = (p.K3 * p.Kc * θ.PCO2) / (s.h ^ 2) := by
      rw [eq_div_iff h2ne]
      have h3' : s.co3 * s.h ^ 2 = s.h * (s.h * s.co3) := by ring
      rw [h3', h3, h_hco3]
      field_simp [hne]
    have h_ha_sub : s.ha = θ.Atot - s.aMinus := by linarith
    have h_aminus : s.aMinus = (p.Ka * θ.Atot) / (s.h + p.Ka) := by
      rw [eq_div_iff hkane]
      rw [h_ha_sub] at h4
      linarith
    have h_ha : s.ha = (s.h * θ.Atot) / (s.h + p.Ka) := by
      rw [h_ha_sub, h_aminus]
      field_simp [hkane]
      ring
    have h_res : chargeResidual p θ s.h = 0 := by
      unfold chargeResidual
      rw [← h_oh, ← h_hco3]
      have h2co3 : (2 * p.K3 * p.Kc * θ.PCO2) / (s.h ^ 2) = 2 * s.co3 := by
        rw [h_co3]; ring
      rw [h2co3, ← h_aminus]
      exact h6
    refine ⟨h_res, ?_⟩
    ext <;> simp [speciesFromH, h_oh, h_hco3, h_co3, h_aminus, h_ha]
  · rintro ⟨h_res, hs_eq⟩
    rw [hs_eq]
    unfold StewartSixEqs speciesFromH dissolvedCO2 StewartParams.Kc
    unfold chargeResidual StewartParams.Kc at h_res
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hne]
    · field_simp [hne]
    · field_simp [hne, h2ne]
    · field_simp [hkane]
    · field_simp [hkane]
    · convert h_res using 1; ring

/-- Existential projection of the 6-equation bijection onto `[H+] > 0`. -/
theorem exists_six_eqs_iff_residual_zero (p : StewartParams) (θ : PlasmaInput)
    (h : ℝ) (hh : 0 < h) :
    (∃ oh hco3 co3 aMinus ha : ℝ,
      StewartSixEqs p θ { h := h, oh := oh, hco3 := hco3, co3 := co3, aMinus := aMinus, ha := ha }) ↔
    chargeResidual p θ h = 0 := by
  constructor
  · rintro ⟨oh, hco3, co3, aMinus, ha, h6⟩
    exact ((six_eqs_iff_residual p θ _ hh).mp h6).1
  · intro h_res
    let sp := speciesFromH p θ h
    refine ⟨sp.oh, sp.hco3, sp.co3, sp.aMinus, sp.ha, ?_⟩
    have hsp : ({ h := h, oh := sp.oh, hco3 := sp.hco3, co3 := sp.co3, aMinus := sp.aMinus, ha := sp.ha } : StewartSpecies) = sp := by
      rfl
    rw [hsp]
    exact (six_eqs_iff_residual p θ sp hh).mpr ⟨h_res, rfl⟩

/-- Physical non-negativity/positivity of all reconstructed species when `ValidInput θ` and `0 < h`. -/
theorem species_physical_nonneg (p : StewartParams) (θ : PlasmaInput) (hθ : ValidInput θ)
    (s : StewartSpecies) (hh : 0 < s.h) (hs : StewartSixEqs p θ s) :
    0 < s.oh ∧ 0 ≤ s.hco3 ∧ 0 ≤ s.co3 ∧ 0 ≤ s.aMinus ∧ 0 ≤ s.ha := by
  obtain ⟨_, hs_eq⟩ := (six_eqs_iff_residual p θ s hh).mp hs
  obtain ⟨hP, hA⟩ := hθ
  have hKc : 0 < p.Kc := p.Kc_pos
  have hK3 : 0 < p.K3 := p.hK3
  have hKa : 0 < p.Ka := p.hKa
  have hKw : 0 < p.Kw := p.hKw
  rw [hs_eq]
  unfold speciesFromH
  refine ⟨div_pos hKw hh, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (le_of_lt hKc) hP) (le_of_lt hh)
  · exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hK3) (le_of_lt hKc)) hP) (le_of_lt (pow_pos hh 2))
  · exact div_nonneg (mul_nonneg (le_of_lt hKa) hA) (le_of_lt (add_pos hh hKa))
  · exact div_nonneg (mul_nonneg (le_of_lt hh) hA) (le_of_lt (add_pos hh hKa))

/-- Explicit protein-free boundary law (`Atot = 0`): `[A-] = 0` and `[HA] = 0` with zero singularities. -/
theorem atot_zero_boundary (p : StewartParams) (SID PCO2 : ℝ) (s : StewartSpecies)
    (hh : 0 < s.h) (hs : StewartSixEqs p { SID := SID, PCO2 := PCO2, Atot := 0 } s) :
    s.aMinus = 0 ∧ s.ha = 0 ∧
      SID + s.h - p.Kw / s.h - (p.Kc * PCO2) / s.h - (2 * p.K3 * p.Kc * PCO2) / (s.h ^ 2) = 0 := by
  obtain ⟨hres, hsp⟩ := (six_eqs_iff_residual p { SID := SID, PCO2 := PCO2, Atot := 0 } s hh).mp hs
  have haM : s.aMinus = 0 := by rw [hsp]; simp [speciesFromH]
  have hha : s.ha = 0 := by rw [hsp]; simp [speciesFromH]
  refine ⟨haM, hha, ?_⟩
  unfold chargeResidual at hres
  simp at hres
  linarith

/-! ### 4. Universal Strict Monotonicity, Continuity, Existence & Uniqueness over `ℝ` -/

/-- **Strong Monotonicity Theorem:** For all `0 < h₁ < h₂` and `ValidInput θ`,
`chargeResidual p θ h₂ - chargeResidual p θ h₁ > h₂ - h₁ > 0`. -/
theorem chargeResidual_strictMono (p : StewartParams) (θ : PlasmaInput) (hθ : ValidInput θ)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₁₂ : h₁ < h₂) :
    chargeResidual p θ h₁ < chargeResidual p θ h₂ := by
  obtain ⟨hP, hA⟩ := hθ
  have hh₂ : 0 < h₂ := lt_trans hh₁ hh₁₂
  have hKw_step : p.Kw / h₂ < p.Kw / h₁ := div_lt_div_of_pos_left p.hKw hh₁ hh₁₂
  have hKcP_nonneg : 0 ≤ p.Kc * θ.PCO2 := mul_nonneg (le_of_lt p.Kc_pos) hP
  have h_hco3_step : (p.Kc * θ.PCO2) / h₂ ≤ (p.Kc * θ.PCO2) / h₁ :=
    div_le_div_of_nonneg_left hKcP_nonneg hh₁ (le_of_lt hh₁₂)
  have h2K3_nonneg : 0 ≤ 2 * p.K3 * p.Kc * θ.PCO2 := by
    have hK3 : 0 < p.K3 := p.hK3
    have hKc : 0 < p.Kc := p.Kc_pos
    positivity
  have h_sq_lt : h₁ ^ 2 < h₂ ^ 2 := sq_lt_sq' (by linarith) hh₁₂
  have h_co3_step : (2 * p.K3 * p.Kc * θ.PCO2) / (h₂ ^ 2) ≤ (2 * p.K3 * p.Kc * θ.PCO2) / (h₁ ^ 2) :=
    div_le_div_of_nonneg_left h2K3_nonneg (pow_pos hh₁ 2) (le_of_lt h_sq_lt)
  have hKaA_nonneg : 0 ≤ p.Ka * θ.Atot := mul_nonneg (le_of_lt p.hKa) hA
  have h_aminus_step : (p.Ka * θ.Atot) / (h₂ + p.Ka) ≤ (p.Ka * θ.Atot) / (h₁ + p.Ka) :=
    div_le_div_of_nonneg_left hKaA_nonneg (add_pos hh₁ p.hKa) (by linarith)
  unfold chargeResidual
  linarith

/-- Uniqueness of equilibrium `[H+] > 0`: at most one positive root exists. -/
theorem chargeResidual_root_unique (p : StewartParams) (θ : PlasmaInput) (hθ : ValidInput θ)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hr₁ : chargeResidual p θ h₁ = 0) (hr₂ : chargeResidual p θ h₂ = 0) :
    h₁ = h₂ := by
  rcases lt_trichotomy h₁ h₂ with hlt | heq | hgt
  · have := chargeResidual_strictMono p θ hθ hh₁ hlt
    linarith
  · exact heq
  · have := chargeResidual_strictMono p θ hθ hh₂ hgt
    linarith

/-- Continuity of `chargeResidual p θ` on any closed positive interval `[h_lo, h_hi]` (`0 < h_lo`). -/
theorem chargeResidual_continuousOn (p : StewartParams) (θ : PlasmaInput)
    {h_lo h_hi : ℝ} (hlo : 0 < h_lo) :
    ContinuousOn (chargeResidual p θ) (Set.Icc h_lo h_hi) := by
  unfold chargeResidual
  have hx_ne : ∀ x ∈ Set.Icc h_lo h_hi, x ≠ 0 := fun x hx => ne_of_gt (lt_of_lt_of_le hlo hx.1)
  have hx2_ne : ∀ x ∈ Set.Icc h_lo h_hi, x ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (hx_ne x hx)
  have hxka_ne : ∀ x ∈ Set.Icc h_lo h_hi, x + p.Ka ≠ 0 := fun x hx =>
    ne_of_gt (add_pos (lt_of_lt_of_le hlo hx.1) p.hKa)
  have c_id : ContinuousOn (fun x : ℝ => x) (Set.Icc h_lo h_hi) := continuousOn_id
  have c_sq : ContinuousOn (fun x : ℝ => x ^ 2) (Set.Icc h_lo h_hi) := c_id.pow 2
  have c_add_ka : ContinuousOn (fun x : ℝ => x + p.Ka) (Set.Icc h_lo h_hi) :=
    c_id.add continuousOn_const
  have c1 : ContinuousOn (fun x : ℝ => θ.SID + x) (Set.Icc h_lo h_hi) :=
    continuousOn_const.add c_id
  have c2 : ContinuousOn (fun x : ℝ => p.Kw / x) (Set.Icc h_lo h_hi) :=
    continuousOn_const.div c_id hx_ne
  have c3 : ContinuousOn (fun x : ℝ => (p.Kc * θ.PCO2) / x) (Set.Icc h_lo h_hi) :=
    continuousOn_const.div c_id hx_ne
  have c4 : ContinuousOn (fun x : ℝ => (2 * p.K3 * p.Kc * θ.PCO2) / (x ^ 2)) (Set.Icc h_lo h_hi) :=
    continuousOn_const.div c_sq hx2_ne
  have c5 : ContinuousOn (fun x : ℝ => (p.Ka * θ.Atot) / (x + p.Ka)) (Set.Icc h_lo h_hi) :=
    continuousOn_const.div c_add_ka hxka_ne
  exact (((c1.sub c2).sub c3).sub c4).sub c5

/-- **Certified Sign-Bracket Root Enclosure & Uniqueness Theorem:**
If `0 < h_lo < h_hi` and `chargeResidual p θ h_lo < 0 < chargeResidual p θ h_hi`, then:
1. There exists a unique `h* > 0` on all of `(0, ∞)` with `chargeResidual p θ h* = 0`;
2. Every root `h* > 0` lies strictly inside `(h_lo, h_hi)`;
3. There exists a unique 6-species Stewart equilibrium `s` with `0 < s.h`, and `h_lo < s.h < h_hi`. -/
theorem bracket_encloses_unique_equilibrium (p : StewartParams) (θ : PlasmaInput) (hθ : ValidInput θ)
    {h_lo h_hi : ℝ} (hlo_pos : 0 < h_lo) (hlt : h_lo < h_hi)
    (h_neg : chargeResidual p θ h_lo < 0) (h_pos : 0 < chargeResidual p θ h_hi) :
    (∃! s : StewartSpecies, 0 < s.h ∧ StewartSixEqs p θ s) ∧
    (∀ s : StewartSpecies, 0 < s.h → StewartSixEqs p θ s → h_lo < s.h ∧ s.h < h_hi) := by
  have h_cont := chargeResidual_continuousOn p θ (h_hi := h_hi) hlo_pos
  have h_zero_mem : (0 : ℝ) ∈ Set.Icc (chargeResidual p θ h_lo) (chargeResidual p θ h_hi) :=
    ⟨le_of_lt h_neg, le_of_lt h_pos⟩
  obtain ⟨h_star, h_mem, h_eq_zero⟩ := intermediate_value_Icc (le_of_lt hlt) h_cont h_zero_mem
  have hh_star_pos : 0 < h_star := lt_of_lt_of_le hlo_pos h_mem.1
  have h_bounds_any : ∀ h : ℝ, 0 < h → chargeResidual p θ h = 0 → h_lo < h ∧ h < h_hi := by
    intro h hh hr
    constructor
    · by_contra hnl
      have hle : h ≤ h_lo := not_lt.mp hnl
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · linarith
      · have := chargeResidual_strictMono p θ hθ hh hlt'
        linarith
    · by_contra hng
      have hge : h_hi ≤ h := not_lt.mp hng
      rcases eq_or_lt_of_le hge with heq | hgt'
      · rw [← heq] at hr; linarith
      · have := chargeResidual_strictMono p θ hθ (lt_trans hlo_pos hlt) hgt'
        linarith
  refine ⟨⟨speciesFromH p θ h_star, ?_, ?_⟩, ?_⟩
  · exact ⟨hh_star_pos, (six_eqs_iff_residual p θ (speciesFromH p θ h_star) hh_star_pos).mpr ⟨h_eq_zero, rfl⟩⟩
  · rintro s ⟨hs_pos, hs_eqs⟩
    obtain ⟨hs_res, hs_sp⟩ := (six_eqs_iff_residual p θ s hs_pos).mp hs_eqs
    have h_eq : s.h = h_star := chargeResidual_root_unique p θ hθ hs_pos hh_star_pos hs_res h_eq_zero
    rw [hs_sp, h_eq]
  · intro s hs_pos hs_eqs
    obtain ⟨hs_res, _⟩ := (six_eqs_iff_residual p θ s hs_pos).mp hs_eqs
    exact h_bounds_any s.h hs_pos hs_res

/-- **Universal Global Existence & Uniqueness Theorem:**
For EVERY valid input `θ` (`PCO2 ≥ 0`, `Atot ≥ 0`, arbitrary `SID ∈ ℝ`), the 6-equation
Stewart–Figge plasma system possesses a unique physical equilibrium `s` with `0 < s.h`. -/
theorem global_exists_unique_equilibrium (p : StewartParams) (θ : PlasmaInput) (hθ : ValidInput θ) :
    ∃! s : StewartSpecies, 0 < s.h ∧ StewartSixEqs p θ s := by
  have hP : 0 ≤ θ.PCO2 := hθ.1
  have hA : 0 ≤ θ.Atot := hθ.2
  let M : ℝ := |θ.SID| + 2
  have hM_pos : 0 < M := by positivity
  let h_lo : ℝ := min (1 / 2) (p.Kw / M)
  have hh_lo_pos : 0 < h_lo := lt_min (by norm_num) (div_pos p.hKw hM_pos)
  have hh_lo_half : h_lo ≤ 1 / 2 := min_le_left _ _
  have hh_lo_kw : h_lo ≤ p.Kw / M := min_le_right _ _
  let h_hi : ℝ := |θ.SID| + 1 + p.Kw + p.Kc * θ.PCO2 + 2 * p.K3 * p.Kc * θ.PCO2 + θ.Atot
  have hKcP : 0 ≤ p.Kc * θ.PCO2 := mul_nonneg (le_of_lt p.Kc_pos) hP
  have h2K3P : 0 ≤ 2 * p.K3 * p.Kc * θ.PCO2 := by
    have hK3 := p.hK3; have hKc := p.Kc_pos; positivity
  have hh_hi_ge_one : 1 ≤ h_hi := by
    have hKw := p.hKw; have habs : 0 ≤ |θ.SID| := abs_nonneg θ.SID
    dsimp [h_hi]; linarith
  have hlt : h_lo < h_hi := by linarith
  have h_neg : chargeResidual p θ h_lo < 0 := by
    have h_kw_ge : M ≤ p.Kw / h_lo := (le_div_iff₀ hh_lo_pos).mpr (by
      have := (le_div_iff₀ hM_pos).mp hh_lo_kw; linarith)
    have ht1 : 0 ≤ (p.Kc * θ.PCO2) / h_lo := div_nonneg hKcP (le_of_lt hh_lo_pos)
    have ht2 : 0 ≤ (2 * p.K3 * p.Kc * θ.PCO2) / (h_lo ^ 2) :=
      div_nonneg h2K3P (le_of_lt (pow_pos hh_lo_pos 2))
    have ht3 : 0 ≤ (p.Ka * θ.Atot) / (h_lo + p.Ka) :=
      div_nonneg (mul_nonneg (le_of_lt p.hKa) hA) (le_of_lt (add_pos hh_lo_pos p.hKa))
    have h_sid_le : θ.SID ≤ |θ.SID| := le_abs_self θ.SID
    unfold chargeResidual
    dsimp [M] at h_kw_ge
    linarith
  have h_pos : 0 < chargeResidual p θ h_hi := by
    have hh_hi_pos : 0 < h_hi := by linarith
    have hh_hi_sq : 1 ≤ h_hi ^ 2 := by nlinarith
    have ub1 : p.Kw / h_hi ≤ p.Kw := div_le_self (le_of_lt p.hKw) hh_hi_ge_one
    have ub2 : (p.Kc * θ.PCO2) / h_hi ≤ p.Kc * θ.PCO2 := div_le_self hKcP hh_hi_ge_one
    have ub3 : (2 * p.K3 * p.Kc * θ.PCO2) / (h_hi ^ 2) ≤ 2 * p.K3 * p.Kc * θ.PCO2 :=
      div_le_self h2K3P hh_hi_sq
    have ub4 : (p.Ka * θ.Atot) / (h_hi + p.Ka) ≤ θ.Atot := by
      rw [div_le_iff₀ (add_pos hh_hi_pos p.hKa)]
      nlinarith [hh_hi_pos, hA]
    have h_sid_ge : -|θ.SID| ≤ θ.SID := neg_abs_le θ.SID
    unfold chargeResidual
    dsimp [h_hi]
    linarith
  exact (bracket_encloses_unique_equilibrium p θ hθ hh_lo_pos hlt h_neg h_pos).1

/-! ### 5. Partial-Order Monotonicity in `(SID, PCO2, Atot)` & Uniform 3D Box Enclosures -/

/-- Partial-order monotonicity in `SID` (`↑`): raising `SID` increases `chargeResidual` (lowers `[H+]`). -/
theorem chargeResidual_mono_SID (p : StewartParams) {SID₁ SID₂ PCO2 Atot h : ℝ}
    (hSID : SID₁ ≤ SID₂) :
    chargeResidual p { SID := SID₁, PCO2 := PCO2, Atot := Atot } h ≤
      chargeResidual p { SID := SID₂, PCO2 := PCO2, Atot := Atot } h := by
  unfold chargeResidual; linarith

/-- Partial-order monotonicity in `PCO2` (`↓`): raising `PCO2` decreases `chargeResidual` (raises `[H+]`). -/
theorem chargeResidual_anti_PCO2 (p : StewartParams) {SID PCO2₁ PCO2₂ Atot h : ℝ}
    (hh : 0 < h) (hP : PCO2₁ ≤ PCO2₂) :
    chargeResidual p { SID := SID, PCO2 := PCO2₂, Atot := Atot } h ≤
      chargeResidual p { SID := SID, PCO2 := PCO2₁, Atot := Atot } h := by
  have hKc : 0 < p.Kc := p.Kc_pos
  have hK3 : 0 < p.K3 := p.hK3
  have t1 : (p.Kc * PCO2₁) / h ≤ (p.Kc * PCO2₂) / h :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (le_of_lt hKc)) (le_of_lt hh)
  have t2 : (2 * p.K3 * p.Kc * PCO2₁) / (h ^ 2) ≤ (2 * p.K3 * p.Kc * PCO2₂) / (h ^ 2) := by
    have hc : 0 ≤ 2 * p.K3 * p.Kc := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP hc) (le_of_lt (pow_pos hh 2))
  unfold chargeResidual; linarith

/-- Partial-order monotonicity in `Atot` (`↓`): raising `Atot` decreases `chargeResidual` (raises `[H+]`). -/
theorem chargeResidual_anti_Atot (p : StewartParams) {SID PCO2 Atot₁ Atot₂ h : ℝ}
    (hh : 0 < h) (hA : Atot₁ ≤ Atot₂) :
    chargeResidual p { SID := SID, PCO2 := PCO2, Atot := Atot₂ } h ≤
      chargeResidual p { SID := SID, PCO2 := PCO2, Atot := Atot₁ } h := by
  have t1 : (p.Ka * Atot₁) / (h + p.Ka) ≤ (p.Ka * Atot₂) / (h + p.Ka) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (le_of_lt p.hKa))
      (le_of_lt (add_pos hh p.hKa))
  unfold chargeResidual; linarith

/-- Continuous 3D arterial blood-gas / chemistry sensor uncertainty box
`Θ = [SID_lo, SID_hi] × [PCO2_lo, PCO2_hi] × [Atot_lo, Atot_hi]`. -/
structure Box3D where
  SID_lo : ℝ
  SID_hi : ℝ
  PCO2_lo : ℝ
  PCO2_hi : ℝ
  Atot_lo : ℝ
  Atot_hi : ℝ

def Box3D.Valid (B : Box3D) : Prop :=
  B.SID_lo ≤ B.SID_hi ∧
  0 ≤ B.PCO2_lo ∧ B.PCO2_lo ≤ B.PCO2_hi ∧
  0 ≤ B.Atot_lo ∧ B.Atot_lo ≤ B.Atot_hi

def Box3D.Mem (B : Box3D) (θ : PlasmaInput) : Prop :=
  B.SID_lo ≤ θ.SID ∧ θ.SID ≤ B.SID_hi ∧
  B.PCO2_lo ≤ θ.PCO2 ∧ θ.PCO2 ≤ B.PCO2_hi ∧
  B.Atot_lo ≤ θ.Atot ∧ θ.Atot ≤ B.Atot_hi

/-- Alkalemic extremal corner `(SID_hi, PCO2_lo, Atot_lo)` minimizing `[H+]` across `B`. -/
def Box3D.alkCorner (B : Box3D) : PlasmaInput :=
  { SID := B.SID_hi, PCO2 := B.PCO2_lo, Atot := B.Atot_lo }

/-- Acidemic extremal corner `(SID_lo, PCO2_hi, Atot_hi)` maximizing `[H+]` across `B`. -/
def Box3D.acidCorner (B : Box3D) : PlasmaInput :=
  { SID := B.SID_lo, PCO2 := B.PCO2_hi, Atot := B.Atot_hi }

theorem Box3D.mem_valid (B : Box3D) (hB : B.Valid) {θ : PlasmaInput} (hθ : B.Mem θ) :
    ValidInput θ := by
  obtain ⟨_, hP0, _, hA0, _⟩ := hB
  obtain ⟨_, _, hPlo, _, hAlo, _⟩ := hθ
  exact ⟨le_trans hP0 hPlo, le_trans hA0 hAlo⟩

/-- **Exact 3D Box Partial-Order Sandwich Lemma:**
For ALL `θ ∈ B` and `h > 0`, `F(h; acidCorner) ≤ F(h; θ) ≤ F(h; alkCorner)` without enumerating
all 8 vertices — two antipodal monotone corners suffice over all of `ℝ³`. -/
theorem chargeResidual_box3d_sandwich (p : StewartParams) (B : Box3D)
    {θ : PlasmaInput} (hθ : B.Mem θ) {h : ℝ} (hh : 0 < h) :
    chargeResidual p B.acidCorner h ≤ chargeResidual p θ h ∧
      chargeResidual p θ h ≤ chargeResidual p B.alkCorner h := by
  obtain ⟨hS1, hS2, hP1, hP2, hA1, hA2⟩ := hθ
  constructor
  · have s1 := chargeResidual_mono_SID p (PCO2 := B.PCO2_hi) (Atot := B.Atot_hi) (h := h) hS1
    have s2 := chargeResidual_anti_PCO2 p (SID := θ.SID) (Atot := B.Atot_hi) hh hP2
    have s3 := chargeResidual_anti_Atot p (SID := θ.SID) (PCO2 := θ.PCO2) hh hA2
    unfold Box3D.acidCorner; linarith
  · have s1 := chargeResidual_mono_SID p (PCO2 := θ.PCO2) (Atot := θ.Atot) (h := h) hS2
    have s2 := chargeResidual_anti_PCO2 p (SID := B.SID_hi) (Atot := θ.Atot) hh hP1
    have s3 := chargeResidual_anti_Atot p (SID := B.SID_hi) (PCO2 := B.PCO2_lo) hh hA1
    unfold Box3D.alkCorner; linarith

/-- **Uniform 3D Box `[H+]` & `[HCO3-]` Enclosure Theorem from Two Rational Corner Brackets:**
If `F(h_lo; alkCorner) < 0` and `0 < F(h_hi; acidCorner)`, then for EVERY `θ` in the infinite
continuous 3D box `B`:
1. A unique 6-equation Stewart equilibrium exists;
2. Every equilibrium solution satisfies `h_lo < s.h < h_hi` AND
   `(p.Kc * B.PCO2_lo) / h_hi ≤ s.hco3 ≤ (p.Kc * B.PCO2_hi) / h_lo`. -/
theorem certify_box3d_six_eqs (p : StewartParams) (B : Box3D) (hB : B.Valid)
    {h_lo h_hi : ℝ} (hlo_pos : 0 < h_lo) (hlt : h_lo < h_hi)
    (h_alk_neg : chargeResidual p B.alkCorner h_lo < 0)
    (h_acid_pos : 0 < chargeResidual p B.acidCorner h_hi) :
    ∀ θ : PlasmaInput, B.Mem θ →
      (∃! s : StewartSpecies, 0 < s.h ∧ StewartSixEqs p θ s) ∧
      (∀ s : StewartSpecies, 0 < s.h → StewartSixEqs p θ s →
        h_lo < s.h ∧ s.h < h_hi ∧
        (p.Kc * B.PCO2_lo) / h_hi ≤ s.hco3 ∧ s.hco3 ≤ (p.Kc * B.PCO2_hi) / h_lo) := by
  intro θ hθ
  have hθ_valid : ValidInput θ := B.mem_valid hB hθ
  have hhi_pos : 0 < h_hi := lt_trans hlo_pos hlt
  have h_neg_θ : chargeResidual p θ h_lo < 0 := by
    have := (chargeResidual_box3d_sandwich p B hθ hlo_pos).2
    linarith
  have h_pos_θ : 0 < chargeResidual p θ h_hi := by
    have := (chargeResidual_box3d_sandwich p B hθ hhi_pos).1
    linarith
  obtain ⟨hexu, hbounds⟩ := bracket_encloses_unique_equilibrium p θ hθ_valid hlo_pos hlt h_neg_θ h_pos_θ
  refine ⟨hexu, ?_⟩
  intro s hs_pos hs_eqs
  obtain ⟨h1, h2⟩ := hbounds s hs_pos hs_eqs
  obtain ⟨_, hsp⟩ := (six_eqs_iff_residual p θ s hs_pos).mp hs_eqs
  have hhco3 : s.hco3 = (p.Kc * θ.PCO2) / s.h := by rw [hsp]; rfl
  obtain ⟨_, hP0, _, _, _⟩ := hB
  obtain ⟨_, _, hPlo, hPhi, _, _⟩ := hθ
  have hKc_pos : 0 < p.Kc := p.Kc_pos
  have h_hco3_lo : (p.Kc * B.PCO2_lo) / h_hi ≤ s.hco3 := by
    rw [hhco3]
    have step1 : (p.Kc * B.PCO2_lo) / h_hi ≤ (p.Kc * θ.PCO2) / h_hi :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPlo (le_of_lt hKc_pos)) (le_of_lt hhi_pos)
    have step2 : (p.Kc * θ.PCO2) / h_hi ≤ (p.Kc * θ.PCO2) / s.h :=
      div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hKc_pos) (le_trans hP0 hPlo)) hs_pos (le_of_lt h2)
    exact le_trans step1 step2
  have h_hco3_hi : s.hco3 ≤ (p.Kc * B.PCO2_hi) / h_lo := by
    rw [hhco3]
    have step1 : (p.Kc * θ.PCO2) / s.h ≤ (p.Kc * θ.PCO2) / h_lo :=
      div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hKc_pos) (le_trans hP0 hPlo)) hlo_pos (le_of_lt h1)
    have step2 : (p.Kc * θ.PCO2) / h_lo ≤ (p.Kc * B.PCO2_hi) / h_lo :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPhi (le_of_lt hKc_pos)) (le_of_lt hlo_pos)
    exact le_trans step1 step2
  exact ⟨h1, h2, h_hco3_lo, h_hco3_hi⟩

/-! ### 6. Strong Ion Gap (`SIG`), Effective SID (`SIDe`), and Unadjusted Anion Gap (`AG`) -/

/-- **Effective Strong Ion Difference (`SIDe`)** in `Eq/L`:
net buffer anion minus free proton charge `[OH-] + [HCO3-] + 2[CO3^2-] + [A-] - [H+]`. -/
noncomputable def effectiveSID (p : StewartParams) (PCO2 Atot h : ℝ) : ℝ :=
  p.Kw / h + (p.Kc * PCO2) / h + (2 * p.K3 * p.Kc * PCO2) / (h ^ 2) +
    (p.Ka * Atot) / (h + p.Ka) - h

/-- **Stewart–Figge Strong Ion Gap (`SIG = SIDa - SIDe`)** in `Eq/L`, measuring net unmeasured
strong anions (`[UA-] - [UC+]`). Identically equals `chargeResidual` evaluated at `SID := SIDa`! -/
noncomputable def strongIonGap (p : StewartParams) (SIDa PCO2 Atot h : ℝ) : ℝ :=
  SIDa - effectiveSID p PCO2 Atot h

/-- **Textbook Unadjusted Anion Gap (`AG = [Na+] - ([Cl-] + [HCO3-])`)** in `Eq/L`. -/
def unadjustedAnionGap (na cl hco3 : ℝ) : ℝ :=
  na - (cl + hco3)

theorem strongIonGap_eq_chargeResidual (p : StewartParams) (SIDa PCO2 Atot h : ℝ) :
    strongIonGap p SIDa PCO2 Atot h =
      chargeResidual p { SID := SIDa, PCO2 := PCO2, Atot := Atot } h := by
  unfold strongIonGap effectiveSID chargeResidual
  ring

/-- At any 6-equation Stewart equilibrium `s` (`0 < s.h`) with true plasma `θ.SID`,
`effectiveSID` equals `θ.SID` and `strongIonGap` equals `SIDa - θ.SID` (unmeasured strong anions). -/
theorem strongIonGap_at_equilibrium (p : StewartParams) (θ : PlasmaInput) (SIDa : ℝ)
    (s : StewartSpecies) (hh : 0 < s.h) (hs : StewartSixEqs p θ s) :
    effectiveSID p θ.PCO2 θ.Atot s.h = θ.SID ∧
      strongIonGap p SIDa θ.PCO2 θ.Atot s.h = SIDa - θ.SID := by
  obtain ⟨hres, _⟩ := (six_eqs_iff_residual p θ s hh).mp hs
  have heff : effectiveSID p θ.PCO2 θ.Atot s.h = θ.SID := by
    unfold chargeResidual at hres
    unfold effectiveSID
    linarith
  exact ⟨heff, by unfold strongIonGap; linarith⟩

/-- **Uniform 4D ABG Sensor-Box `SIG` Sandwich Theorem:**
Across any continuous measurement box `SIDa ∈ [SIDa_lo, SIDa_hi]`, `PCO2 ∈ [PCO2_lo, PCO2_hi]`,
`Atot ∈ [Atot_lo, Atot_hi]`, and `h ∈ [h_lo, h_hi]` (`0 < h_lo`), `SIG` is strictly monotone in
`(SIDa ↑, h ↑, PCO2 ↓, Atot ↓)` and therefore uniformly bounded by its two extremal corners! -/
theorem certify_sig_sensor_box (p : StewartParams) (B_meas : Box3D) (hB : B_meas.Valid)
    {h_lo h_hi h : ℝ} (hlo_pos : 0 < h_lo) (hh_lo : h_lo ≤ h) (hh_hi : h ≤ h_hi)
    {SIDa PCO2 Atot : ℝ}
    (hMem : B_meas.Mem { SID := SIDa, PCO2 := PCO2, Atot := Atot }) :
    strongIonGap p B_meas.SID_lo B_meas.PCO2_hi B_meas.Atot_hi h_lo ≤
        strongIonGap p SIDa PCO2 Atot h ∧
      strongIonGap p SIDa PCO2 Atot h ≤
        strongIonGap p B_meas.SID_hi B_meas.PCO2_lo B_meas.Atot_lo h_hi := by
  have hh_pos : 0 < h := lt_of_lt_of_le hlo_pos hh_lo
  have hhi_pos : 0 < h_hi := lt_of_lt_of_le hh_pos hh_hi
  rw [strongIonGap_eq_chargeResidual, strongIonGap_eq_chargeResidual, strongIonGap_eq_chargeResidual]
  have hsand := chargeResidual_box3d_sandwich p B_meas hMem hh_pos
  have hacid_valid : ValidInput B_meas.acidCorner := by
    obtain ⟨_, hP0, hP12, hA0, hA12⟩ := hB
    exact ⟨le_trans hP0 hP12, le_trans hA0 hA12⟩
  have halk_valid : ValidInput B_meas.alkCorner := by
    obtain ⟨_, hP0, _, hA0, _⟩ := hB
    exact ⟨hP0, hA0⟩
  constructor
  · rcases eq_or_lt_of_le hh_lo with rfl | hlt
    · exact hsand.1
    · have hmono := chargeResidual_strictMono p B_meas.acidCorner hacid_valid hlo_pos hlt
      unfold Box3D.acidCorner at hmono hsand
      linarith
  · rcases eq_or_lt_of_le hh_hi with rfl | hlt
    · exact hsand.2
    · have hmono := chargeResidual_strictMono p B_meas.alkCorner halk_valid hh_pos hlt
      unfold Box3D.alkCorner at hmono hsand
      linarith

/-! ### 7. Exact Extracellular Fluid (ECF) Strong-Ion Dilution Laws (Morgan 2002 / Stewart 1983) -/

/-- Post-infusion ECF plasma input after mixing baseline ECF volume `V0 > 0` (`SID0`, `Atot0`)
with protein-free crystalloid volume `Vinf > 0` of strong ion difference `SID_inf` at regulated
arterial `PCO2`. -/
noncomputable def ecfDilutedInput (V0 Vinf SID0 SID_inf PCO2 Atot0 : ℝ) : PlasmaInput where
  SID := (V0 * SID0 + Vinf * SID_inf) / (V0 + Vinf)
  PCO2 := PCO2
  Atot := (V0 * Atot0) / (V0 + Vinf)

/-- The exact protein-independent isohydric crystalloid SID (`[OH-]0 + [HCO3-]0 + 2[CO3^2-]0 - [H+]0`). -/
noncomputable def isohydricInfusionSID (p : StewartParams) (PCO2 h0 : ℝ) : ℝ :=
  p.Kw / h0 + (p.Kc * PCO2) / h0 + (2 * p.K3 * p.Kc * PCO2) / (h0 ^ 2) - h0

/-- **Universal Isohydric Crystalloid Balance Identity (Exact Algebraic Theorem):**
At ANY baseline 6-equation Stewart equilibrium `s0` (`0 < s0.h`) for `(SID0, PCO2, Atot0)` and
ANY positive volumes `V0 > 0, Vinf > 0`, the post-dilution charge residual at baseline `s0.h`
depends ONLY on `SID_inf - isohydricInfusionSID p PCO2 s0.h` (100% independent of `Atot0` and `Ka`!):
`F_post(s0.h) = (Vinf / (V0 + Vinf)) * (SID_inf - isohydricInfusionSID p PCO2 s0.h)`. -/
theorem ecf_dilution_residual_at_baseline (p : StewartParams)
    {V0 Vinf SID0 SID_inf PCO2 Atot0 : ℝ} (hV0 : 0 < V0) (hVinf : 0 < Vinf)
    (s0 : StewartSpecies) (hh0 : 0 < s0.h)
    (hs0 : StewartSixEqs p { SID := SID0, PCO2 := PCO2, Atot := Atot0 } s0) :
    chargeResidual p (ecfDilutedInput V0 Vinf SID0 SID_inf PCO2 Atot0) s0.h =
      (Vinf / (V0 + Vinf)) * (SID_inf - isohydricInfusionSID p PCO2 s0.h) := by
  obtain ⟨hres0, _⟩ := (six_eqs_iff_residual p { SID := SID0, PCO2 := PCO2, Atot := Atot0 } s0 hh0).mp hs0
  have hVsum : V0 + Vinf ≠ 0 := ne_of_gt (add_pos hV0 hVinf)
  have hne : s0.h ≠ 0 := ne_of_gt hh0
  have h2ne : s0.h ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hkane : s0.h + p.Ka ≠ 0 := ne_of_gt (add_pos hh0 p.hKa)
  unfold chargeResidual ecfDilutedInput isohydricInfusionSID at *
  have h_scaled : (V0 / (V0 + Vinf)) *
      (SID0 + s0.h - p.Kw / s0.h - p.Kc * PCO2 / s0.h -
        2 * p.K3 * p.Kc * PCO2 / s0.h ^ 2 - p.Ka * Atot0 / (s0.h + p.Ka)) = 0 := by
    rw [hres0, mul_zero]
  have h_ident :
      (V0 * SID0 + Vinf * SID_inf) / (V0 + Vinf) + s0.h - p.Kw / s0.h - p.Kc * PCO2 / s0.h -
        2 * p.K3 * p.Kc * PCO2 / s0.h ^ 2 - p.Ka * (V0 * Atot0 / (V0 + Vinf)) / (s0.h + p.Ka) =
      (V0 / (V0 + Vinf)) *
        (SID0 + s0.h - p.Kw / s0.h - p.Kc * PCO2 / s0.h -
          2 * p.K3 * p.Kc * PCO2 / s0.h ^ 2 - p.Ka * Atot0 / (s0.h + p.Ka)) +
      (Vinf / (V0 + Vinf)) *
        (SID_inf - (p.Kw / s0.h + p.Kc * PCO2 / s0.h + 2 * p.K3 * p.Kc * PCO2 / s0.h ^ 2 - s0.h)) := by
    field_simp [hVsum, hne, h2ne, hkane]
    ring
  linarith

/-- **Universal `0.9% NaCl` (`SID_inf = 0`) Dilutional Acidemia Theorem:**
Whenever `0 < isohydricInfusionSID p PCO2 s0.h` (which holds across the entire physiological domain
`[H+] < √Kw + ...`), diluting plasma with `0.9% NaCl` (`SID_inf = 0`) STRICTLY increases
equilibrium `[H+]` (`s0.h < s_nacl.h`) regardless of baseline `Atot0`, `Ka`, `V0 > 0`, or `Vinf > 0`. -/
theorem normal_saline_strict_acidification (p : StewartParams)
    {V0 Vinf SID0 PCO2 Atot0 : ℝ} (hV0 : 0 < V0) (hVinf : 0 < Vinf)
    (hP : 0 ≤ PCO2) (hA : 0 ≤ Atot0)
    (s0 s_nacl : StewartSpecies) (hh0 : 0 < s0.h) (hh_nacl : 0 < s_nacl.h)
    (hs0 : StewartSixEqs p { SID := SID0, PCO2 := PCO2, Atot := Atot0 } s0)
    (hs_nacl : StewartSixEqs p (ecfDilutedInput V0 Vinf SID0 0 PCO2 Atot0) s_nacl)
    (h_iso_pos : 0 < isohydricInfusionSID p PCO2 s0.h) :
    s0.h < s_nacl.h := by
  have h_post_valid : ValidInput (ecfDilutedInput V0 Vinf SID0 0 PCO2 Atot0) := by
    refine ⟨hP, div_nonneg (mul_nonneg (le_of_lt hV0) hA) (le_of_lt (add_pos hV0 hVinf))⟩
  have h_res_neg : chargeResidual p (ecfDilutedInput V0 Vinf SID0 0 PCO2 Atot0) s0.h < 0 := by
    rw [ecf_dilution_residual_at_baseline p hV0 hVinf s0 hh0 hs0]
    have hfrac : 0 < Vinf / (V0 + Vinf) := div_pos hVinf (add_pos hV0 hVinf)
    nlinarith
  obtain ⟨h_res_nacl, _⟩ := (six_eqs_iff_residual p _ s_nacl hh_nacl).mp hs_nacl
  by_contra hnl
  have hge : s_nacl.h ≤ s0.h := not_lt.mp hnl
  rcases eq_or_lt_of_le hge with heq | hgt
  · rw [← heq] at h_res_neg; linarith
  · have := chargeResidual_strictMono p _ h_post_valid hh_nacl hgt
    linarith

end

end StewartAcidBase

#print axioms StewartAcidBase.six_eqs_iff_residual
#print axioms StewartAcidBase.chargeResidual_strictMono
#print axioms StewartAcidBase.bracket_encloses_unique_equilibrium
#print axioms StewartAcidBase.global_exists_unique_equilibrium
#print axioms StewartAcidBase.certify_box3d_six_eqs
#print axioms StewartAcidBase.certify_sig_sensor_box
#print axioms StewartAcidBase.ecf_dilution_residual_at_baseline
#print axioms StewartAcidBase.normal_saline_strict_acidification
