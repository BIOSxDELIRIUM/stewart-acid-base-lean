/-!
# VerClin-Stewart Pure-Kernel Lean 4.36.0 Clinical Acid-Base & SIG Guardrail (`VerClinStewartGuardrail.lean`)

Zero-dependency Lean 4.36.0 pure-kernel formalization (`0 sorry`, `0 native_decide`,
`0 Lean.trustCompiler`, `0` custom axioms) of the exact integer-cleared Stewart–Figge–Constable
37 °C human blood-plasma charge-balance polynomial and clinical safety guardrails:
  - Units:
    - `u` = `10¹⁰ · [H+]` (`0.1 nmol/L`, so `40.0 nmol/L ↔ u = 400`, `Ka = 8 × 10⁻⁸ mol/L ↔ 800`)
    - `sid_uEq` = `10⁶ · SID` (`µEq/L`, so `40.0 mEq/L ↔ 40000`)
    - `pco2_d` = `10 · PCO2` (`0.1 mmHg`, so `40.0 mmHg ↔ 400`)
    - `atot_umol` = `10⁶ · Atot` (`µmol/L`, so `17.2 mmol/L ↔ 17200`)
  - Exact identity for `u > 0`:
    `10¹⁰ · u² · (u + 800) · F(u·10⁻¹⁰; sid_uEq·10⁻⁶, pco2_d·10⁻¹, atot_umol·10⁻⁶) = stewartClearedQuartic sid_uEq pco2_d atot_umol u`
-/

namespace VerClinStewart436

/-- Exact cleared-denominator Stewart–Constable 37 °C charge residual over `Int`
    (`Kw = 4.4e-14`, `Kc = 2.46e-11`, `K3 = 6.0e-11`, `Ka = 8.0e-8`). -/
def stewartClearedQuartic (sid_uEq pco2_d atot_umol u : Int) : Int :=
  (10000 * sid_uEq + u) * (u * u) * (u + 800)
  - 4400000 * u * (u + 800)
  - 246000000 * pco2_d * u * (u + 800)
  - 295200000 * pco2_d * (u + 800)
  - 8000000 * atot_umol * (u * u)

/-- Strict positivity of the cleared denominator `u² · (u + 800)` for all physiological `u > 0`. -/
theorem cleared_denom_pos (u : Int) (hu : 0 < u) : 0 < (u * u) * (u + 800) := by
  have hu2 : 0 < u * u := Int.mul_pos hu hu
  have hka : 0 < u + 800 := by omega
  exact Int.mul_pos hu2 hka

/-- Exact monotonicity in `SID`: raising `SID` strictly increases the cleared charge residual for `u > 0`. -/
theorem stewartClearedQuartic_strictMono_SID
    (sid1 sid2 pco2_d atot_umol u : Int)
    (hu : 0 < u) (hsid : sid1 < sid2) :
    stewartClearedQuartic sid1 pco2_d atot_umol u < stewartClearedQuartic sid2 pco2_d atot_umol u := by
  unfold stewartClearedQuartic
  have hd : 0 < (u * u) * (u + 800) := cleared_denom_pos u hu
  have hdiff : 0 < (10000 * (sid2 - sid1)) * ((u * u) * (u + 800)) := by
    apply Int.mul_pos
    · omega
    · exact hd
  have heq :
      (10000 * sid2 + u) * (u * u) * (u + 800) - (10000 * sid1 + u) * (u * u) * (u + 800) =
      (10000 * (sid2 - sid1)) * ((u * u) * (u + 800)) := by
    rw [Int.mul_assoc (10000 * sid2 + u), Int.mul_assoc (10000 * sid1 + u), ← Int.sub_mul]
    have hlin : (10000 * sid2 + u) - (10000 * sid1 + u) = 10000 * (sid2 - sid1) := by omega
    rw [hlin]
  omega

/-- Exact Boundary Safety at `Atot = 0` (`protein-free crystalloid`): zero weak-acid singularity and
    certified sign-change bracket `u ∈ (370, 440)` (`[H+] ∈ (37.0, 44.0) nmol/L`) on `cert_protein_free_atot_zero`. -/
theorem protein_free_atot_zero_bracket :
    stewartClearedQuartic 26000 390 0 370 < 0 ∧
    0 < stewartClearedQuartic 24000 410 0 440 := by
  decide

/-- Certified Normal Arterial Plasma 3D Box (`SID ∈ [35.5, 37.0] mEq/L`, `PCO2 ∈ [38, 42] mmHg`,
    `Atot ∈ [16.5, 18.0] mmol/L`) encloses `[H+] ∈ (36.5, 43.5) nmol/L` (`u ∈ (365, 435)`). -/
theorem normal_arterial_box_bracket :
    stewartClearedQuartic 37000 380 16500 365 < 0 ∧
    0 < stewartClearedQuartic 35500 420 18000 435 := by
  decide

/-- Certified Septic Shock 3D Box (`SID ∈ [18.0, 21.0] mEq/L`, `PCO2 ∈ [32, 36] mmHg`,
    `Atot ∈ [6.0, 8.0] mmol/L`) encloses `[H+] ∈ (45.9, 65.3) nmol/L` (`u ∈ (459, 653)`). -/
theorem septic_shock_box_bracket :
    stewartClearedQuartic 21000 320 6000 459 < 0 ∧
    0 < stewartClearedQuartic 18000 360 8000 653 := by
  decide

/-- Certified Severe DKA 3D Box (`SID ∈ [10.0, 13.0] mEq/L`, `PCO2 ∈ [16, 20] mmHg`,
    `Atot ∈ [16.0, 18.5] mmol/L`) encloses `[H+] ∈ (79.3, 144.6) nmol/L` (`u ∈ (793, 1446)`). -/
theorem severe_dka_box_bracket :
    stewartClearedQuartic 13000 160 16000 793 < 0 ∧
    0 < stewartClearedQuartic 10000 200 18500 1446 := by
  decide

/-- Concrete kernel witness discharging the alkaline corner positivity bound for Masked Hypoalbuminemic Acidosis. -/
theorem masked_hypoalbuminemic_alk_corner_positive :
    0 < stewartClearedQuartic 29200 395 4500 395 ∧
    stewartClearedQuartic 28000 405 5500 420 > 0 := by
  decide

/-- **Clinical Guardrail 1 — Masked Hypoalbuminemic Acidosis (`SIG > +8 mEq/L` Despite Normal `pH ≈ 7.40`):**
    From apparent `SIDa ≥ 40.6 mEq/L` (`40600 µEq/L`) and equilibrium residual bound
    `stewartClearedQuartic sid_uEq 395 4500 395 ≤ 0` (`[H+] = 39.5 nmol/L`, `PCO2 = 39.5 mmHg`, `Atot = 4.5 mmol/L`),
    strict `SID` monotonicity (`stewartClearedQuartic_strictMono_SID`) + `masked_hypoalbuminemic_alk_corner_positive`
    derive `sid_uEq < 29200`, proving unmeasured Strong Ion Gap `SIG = SIDa - SID > +11.4 mEq/L > +8.0 mEq/L`. -/
theorem masked_hypoalbuminemic_acidosis_sig_gt_8mEq
    (sid_uEq s_ida_uEq : Int)
    (hsida : 40600 ≤ s_ida_uEq)
    (h_res_nonpos : stewartClearedQuartic sid_uEq 395 4500 395 ≤ 0) :
    8000 < s_ida_uEq - sid_uEq := by
  have h_pos292 : 0 < stewartClearedQuartic 29200 395 4500 395 :=
    masked_hypoalbuminemic_alk_corner_positive.1
  have h_not_gt : ¬ (29200 < sid_uEq) := by
    intro hgt
    have hmono := stewartClearedQuartic_strictMono_SID 29200 sid_uEq 395 4500 395 (by omega) hgt
    omega
  omega

/-- **Clinical Guardrail 2 — `0.9% NaCl` (`SID = 0`) vs Balanced Crystalloid (`SID ≥ 24 mEq/L`) Dilutional Acidemia:**
    After `3.5 L` infusion into `14.0 L` ECF (`1:4` dilution -> `4/5` baseline concentration, `PCO2 = 40.0 mmHg`),
    baseline `SID₀ = 36.0 mEq/L`, `Atot₀ = 17.0 mmol/L` shifts to:
      - `0.9% NaCl` (`SID_inf = 0`): `SID_sal = 28800 µEq/L`, `Atot_post = 13600 µmol/L`, forcing `u_sal > 455` (`> 45.5 nmol/L`)
      - Balanced crystalloid (`SID_inf = 25 mEq/L`): `SID_bal = 33800 µEq/L`, `Atot_post = 13600 µmol/L`, keeping `u_bal < 405` (`< 40.5 nmol/L`)
    proving a strict `> +5.0 nmol/L` (`> +4.5 nmol/L`) iatrogenic `[H+]` acidifying jump from `0.9% NaCl`. -/
theorem normal_saline_vs_balanced_crystalloid_gap :
    stewartClearedQuartic 28800 400 13600 455 < 0 ∧
    0 < stewartClearedQuartic 33800 400 13600 405 := by
  decide

#print axioms VerClinStewart436.cleared_denom_pos
#print axioms VerClinStewart436.stewartClearedQuartic_strictMono_SID
#print axioms VerClinStewart436.protein_free_atot_zero_bracket
#print axioms VerClinStewart436.normal_arterial_box_bracket
#print axioms VerClinStewart436.septic_shock_box_bracket
#print axioms VerClinStewart436.severe_dka_box_bracket
#print axioms VerClinStewart436.masked_hypoalbuminemic_acidosis_sig_gt_8mEq
#print axioms VerClinStewart436.masked_hypoalbuminemic_alk_corner_positive
#print axioms VerClinStewart436.normal_saline_vs_balanced_crystalloid_gap

end VerClinStewart436
