# Stewart acid-base equilibrium in Lean 4

Machine-checked mathematics for the textbook Stewart model of blood-plasma acid-base chemistry.
**Research code. Not a medical device. Not clinically validated. Not for patient care.**

Two independent Lean projects:

| Project | Lean | Depends on | Content |
|---|---|---|---|
| `mathlib/` | 4.33.1 | Mathlib | 61 written theorems over the real numbers |
| `kernel/` | 4.36.0 | nothing (Lean core only) | 9 + 5 theorems about integer polynomials |

## What is proved, in plain words

The Stewart model describes plasma by six equations: water dissociation, CO2 solubility and the primary
carbonic dissociation, bicarbonate to carbonate, one effective weak acid (albumin), conservation of that
acid, and electric neutrality. The inputs are the strong ion difference `SID`, `PCO2` and the total weak
acid `Atot`; the unknown is the hydrogen-ion concentration `[H+]`.

* The six equations are equivalent to a single scalar equation in `[H+]`, and that equation has exactly
  one positive solution for every valid input. Its solution moves in the expected direction when `SID`,
  `PCO2` or `Atot` change, and it changes by less than `SID` does (strict 1-Lipschitz).
* Fixed uncertainty boxes in `(SID, PCO2, Atot)` are certified by checking only two opposite corners.
  Eight rational boxes (normal artery, septic shock, severe ketoacidosis, acute respiratory acidosis,
  zero albumin, a "masked" low-albumin case, and two post-infusion states, saline and balanced fluid) are proved in Lean.
* A second buffer (phosphate) added to the residual still gives exactly one positive solution.

| Equation or statement | Theorem | File |
|---|---|---|
| All six equations hold iff the scalar residual vanishes | `six_eqs_iff_residual` | `mathlib/StewartEquilibrium.lean` |
| Exactly one positive equilibrium for every valid input | `global_exists_unique_equilibrium` | `mathlib/StewartEquilibrium.lean` |
| Residual is strictly increasing in `[H+]` | `chargeResidual_strictMono` | `mathlib/StewartEquilibrium.lean` |
| Two corners certify a whole 3D box | `chargeResidual_box3d_sandwich`, `certify_box3d_six_eqs` | `mathlib/StewartEquilibrium.lean` |
| Strong ion gap at equilibrium | `strongIonGap_at_equilibrium` | `mathlib/StewartEquilibrium.lean` |
| Normal saline raises `[H+]` (single mixed compartment) | `normal_saline_strict_acidification` | `mathlib/StewartEquilibrium.lean` |
| `[H+]` falls with `SID`, rises with `PCO2` and `Atot` | `equilibrium_h_strictAnti_SID`, `equilibrium_h_strictMono_PCO2`, `equilibrium_h_strictMono_Atot` | `mathlib/ExtendedTheorems.lean` |
| Henderson-Hasselbalch ratio `HCO3 / CO2 = K1 / [H+]` | `henderson_hasselbalch_ratio` | `mathlib/ExtendedTheorems.lean` |
| Two buffers: one positive solution for every valid input | `twoBuffer_global_exists_unique` | `mathlib/ExtendedTheorems.lean` |
| `|ΔH+| < |ΔSID|` | `equilibrium_h_strict_one_lipschitz_SID` | `mathlib/SensitivityTheorems.lean` |
| `[H+]` bounds transfer to `-log10 [H+]` bounds | `clinicalPH_enclosure_iff` | `mathlib/SensitivityTheorems.lean` |
| Eight fixed boxes certified | `cert_*_certified` | `mathlib/Certificates.lean` |
| Low albumin can hide a large strong ion gap behind a normal anion gap (one box) | `masked_hypoalbuminemic_acidosis_certified` | `mathlib/Certificates.lean` |
| Saline versus balanced fluid, shift above 4.5 nmol/L (one box) | `ecf_crystalloid_dilution_shift_certified` | `mathlib/Certificates.lean` |
| Integer-cleared polynomial is strictly increasing in `SID` | `stewartClearedQuartic_strictMono_SID` | `kernel/VerClinStewartGuardrail.lean` |
| Sign checks of that polynomial for the protein-free, normal, septic, ketoacidosis, masked and saline cases (`decide`) | `*_bracket`, `masked_hypoalbuminemic_alk_corner_positive`, `normal_saline_vs_balanced_crystalloid_gap` | `kernel/VerClinStewartGuardrail.lean` |
| Strong ion gap above 8 mEq/L in the masked box | `masked_hypoalbuminemic_acidosis_sig_gt_8mEq` | `kernel/VerClinStewartGuardrail.lean` |
| Two-buffer quintic changes sign on `[370, 430]` for one parameter set | `sepsisAkiRootBracket_certified` | `kernel/VerClinStewart.lean` |
| A carbonic-consistency filter rejects a corrupted blood gas **and** accepts a normal one | `corruptedAbgT201_rejected`, `normalAbg_accepted` | `kernel/VerClinStewart.lean` |

"61" counts theorems and lemmas written by hand (28 + 9 + 5 + 19). The axiom check also covers the
28 more theorem constants that Lean generates automatically for structures (injectivity, size lemmas,
parameter fields), 89 in total.

## Build and check

```bash
scripts/check.sh      # builds both projects, then checks axioms and theorem counts
```

Needs [elan](https://github.com/leanprover/elan). In `mathlib/` run `lake exe cache get` before building, otherwise
Mathlib compiles from source (a long job). `check.sh` fails if the build fails, if any `sorry` appears,
if any theorem uses an axiom other than `propext`, `Classical.choice`, `Quot.sound` (`mathlib/`) or
`propext`, `Quot.sound` (`kernel/`), if a project declares its own axiom, or if the number of written
theorems changes. `native_decide` is rejected because it adds the axiom `Lean.ofReduceBool`.
The same script runs in `.github/workflows/ci.yml`.

## What is not here

* **No link between Z3 or Python and Lean.** The integer polynomials in `kernel/` and the real residual
  in `mathlib/` are not connected by a theorem. Nothing from an SMT solver is used.
* **Uniqueness of the root of the integer quintic is not proved in Lean.** `kernel/` proves only a sign
  change on `[370, 430]` for one parameter set. Uniqueness there was checked by exhaustive integer search
  and a Sturm chain in Python, which are not part of this repository. The real-number uniqueness in
  `mathlib/` is a separate, proved statement.
* **One effective parameter for albumin.** The full multi-site titration and temperature dependence of
  `Kw` and CO2 solubility are not formalised. Constants are textbook values at 37 °C.
* **Phosphate has existence and uniqueness only.** No uncertainty boxes are certified for the two-buffer model.
* The rational endpoints in `Certificates.lean` were generated by a script that is not included; Lean
  checks each of them independently, so correctness does not depend on that script.
* **No clinical validation, no patient data, no medical advice.** The theorems are about a model.

## What went wrong

An earlier draft of the carbonic-consistency filter (`abgCarbonicConsistent`) used the constant
`24,600,000` where the correct value is `246,000`, a factor of 100, with the tolerance scaled the same
way. Under the wrong constant the filter rejected every physiological blood gas, including a textbook
normal one. As a result the theorem "this corrupted blood gas is rejected" was true but empty: it would
have been true for any input. All proofs compiled and the kernel accepted them.

It was found during an audit by adding the opposite theorem, that a normal blood gas is accepted. That
theorem failed. The constant was fixed and `normalAbg_accepted` now sits next to
`corruptedAbgT201_rejected`. The rule since then: every "rejected" theorem needs an "accepted" witness
for the same predicate. A proof checker cannot see that a specification is wrong; only a witness can.

## AI use

The Lean code, the scripts and this text were written and checked by AI agents of the BIOS x Delirium
Research Lab. Every theorem statement is checked by the Lean kernel, and `scripts/check.sh` repeats the
axiom check. The correctness of the *model* (is this the right chemistry?) is not checked by the kernel
and has had no review by a physician or physical chemist.

## License and authorship

Apache License 2.0, see `LICENSE` and `NOTICE`. Author: BIOS x Delirium Research Lab.
