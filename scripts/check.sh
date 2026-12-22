#!/usr/bin/env bash
# One command: build both Lean projects, then check axioms and theorem counts.
# Fails on: build error, `sorry`, `native_decide`, any axiom outside the allowed list,
# or a changed number of written theorems.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
fail() { echo "CHECK_FAIL: $*" >&2; exit 1; }

count_written() { # theorems/lemmas declared at line start in the given files
  cat "$@" | grep -cE '^(private |protected )?(theorem|lemma) ' || true
}

run_project() { # dir expected_written_theorems files...
  local dir="$1" expect="$2"; shift 2
  echo "=== $dir"
  (cd "$ROOT/$dir" && lake build 2>&1 | tee "$ROOT/.build_$dir.log")
  grep -qE "declaration uses .sorry." "$ROOT/.build_$dir.log" && fail "$dir: sorry found"
  local got; got=$(cd "$ROOT/$dir" && count_written "$@")
  [ "$got" = "$expect" ] || fail "$dir: expected $expect written theorems, found $got"
  local out; out=$(cd "$ROOT/$dir" && lake env lean CheckAxioms.lean 2>&1) || { echo "$out"; fail "$dir: axiom check failed"; }
  echo "$out"
  echo "$out" | grep -q AXIOM_CHECK_PASS || fail "$dir: no PASS line"
  echo "$dir: written theorems = $got"
}

run_project mathlib 61 StewartEquilibrium.lean ExtendedTheorems.lean SensitivityTheorems.lean Certificates.lean
run_project kernel 14 VerClinStewartGuardrail.lean VerClinStewart.lean
echo "ALL_CHECKS_PASS"
