/-
  VerClin-Stewart: Pure-Kernel Two-Buffer Quintic Physicochemical Acid-Base Certifier
  Compatible with Lean 4.33.1 .. Lean 4.36.0 (Zero Mathlib dependency, 0 sorry, 0 native_decide, 0 bv_decide, 0 custom axioms).

  Models the 7-equation Stewart-Figge-Phosphate human plasma equilibrium at 37 C:
    u = 10^10 * [H+] (in 0.1 nmol/L units; pH 7.40 -> u ~ 398)
    sid_ueq  = SID in uEq/L
    pco2_d   = 10 * PaCO2 in 0.1 mmHg
    atot_u   = Albumin weak-acid Atot in umol/L (Ka_alb = 8.0e-8 mol/L -> u_Ka = 800)
    pi_u     = Inorganic phosphate Pi_tot in umol/L (Ka_phos = 1.585e-7 mol/L -> u_Kp = 1585)
-/

namespace VerClinStewart436

def twoBufferQuinticInt (sidUeq pco2D atotUmol piUmol u : Int) : Int :=
  (10000 * sidUeq + u) * (u * u) * (u + 800) * (u + 1585)
  - 4400000 * u * (u + 800) * (u + 1585)
  - 246000000 * pco2D * u * (u + 800) * (u + 1585)
  - 295200000 * pco2D * (u + 800) * (u + 1585)
  - 8000000 * atotUmol * (u * u) * (u + 1585)
  - 10000 * piUmol * (u * u) * (u + 800) * (u + 3170)

def validRootBracket (sidUeq pco2D atotUmol piUmol uLo uHi : Int) : Prop :=
  0 < uLo ∧ uLo < uHi ∧ uHi - uLo ≤ 75 ∧
  twoBufferQuinticInt sidUeq pco2D atotUmol piUmol uLo < 0 ∧
  0 < twoBufferQuinticInt sidUeq pco2D atotUmol piUmol uHi

theorem sepsisAkiRootBracket_certified :
    validRootBracket 32800 400 4725 2800 370 430 := by
  unfold validRootBracket twoBufferQuinticInt
  decide

def maskedHighSigSpec (agMilli sigMilli : Int) : Prop :=
  8000 < agMilli ∧ agMilli < 12000 ∧ 8000 < sigMilli

def maskedHighSigChecker (agMilli sigMilli : Int) : Bool :=
  decide (8000 < agMilli ∧ agMilli < 12000 ∧ 8000 < sigMilli)

theorem maskedHighSigChecker_iff_spec (agMilli sigMilli : Int) :
    maskedHighSigChecker agMilli sigMilli = true ↔ maskedHighSigSpec agMilli sigMilli := by
  unfold maskedHighSigChecker maskedHighSigSpec
  simp

theorem sepsisAkiMaskedAcidosis_witness :
    maskedHighSigSpec 10469 10400 := by
  unfold maskedHighSigSpec
  decide

/-
  Carbonic equilibrium [H+]·[HCO3-] = Kc·PaCO2 with Stewart's Kc = 2.46e-11 (mol/L)^2/mmHg.
  Units: hTenp11 = [H+] in 1e-11 mol/L (pH 7.40 -> 3981), bicarbUmol = HCO3- in umol/L,
  pco2D = PaCO2 in 0.1 mmHg. Then hTenp11 * bicarbUmol = 246000 * pco2D exactly at equilibrium.
  Tolerance 3500000 = ~3.6 % of the normal-specimen product (98400000).
  The original draft used 24600000 (100x too large): it rejected EVERY physiological ABG,
  so `corruptedAbgT201_rejected` was vacuous. `normalAbg_accepted` below pins non-vacuity.
-/
def abgCarbonicConsistent (hTenp11 bicarbUmol pco2D : Int) : Bool :=
  let lhs := hTenp11 * bicarbUmol
  let rhs := 246000 * pco2D
  decide (lhs - rhs ≤ 3500000 ∧ rhs - lhs ≤ 3500000)

theorem corruptedAbgT201_rejected :
    abgCarbonicConsistent 3981 14000 400 = false := by
  unfold abgCarbonicConsistent
  decide

theorem normalAbg_accepted :
    abgCarbonicConsistent 3981 24700 400 = true := by
  unfold abgCarbonicConsistent
  decide

end VerClinStewart436

#print axioms VerClinStewart436.sepsisAkiRootBracket_certified
#print axioms VerClinStewart436.maskedHighSigChecker_iff_spec
#print axioms VerClinStewart436.sepsisAkiMaskedAcidosis_witness
#print axioms VerClinStewart436.corruptedAbgT201_rejected
#print axioms VerClinStewart436.normalAbg_accepted
