module

import KAWANegative
import Mathlib.Util.AssertNoSorry

/-! # KAWA public API regression and transitive trust boundary -/

open Lean Elab Command
open scoped Matrix.Norms.Frobenius ComplexOrder NNReal

example (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    A.trace ≤ Complex.ofReal (n + ε : ℝ) → Complex.ofReal (1 - ε) ≤ A.det →
    ‖A - 1‖ ^ 2 ≤ C * ε := KAWA.hilbertSchmidt_estimate n

example : ¬ KAWA.GHConverges (fun t => KAWA.Flat.Torus (KAWA.Flat.parameter t))
    (AddCircle (1 : ℝ)) := KAWA.Flat.not_converges_to_circle

example : KAWA.GHConverges (fun t => KAWA.Flat.Torus (KAWA.Flat.parameter t))
    Unit := KAWA.Flat.collapses_to_point

run_cmd do
  let env ← getEnv
  let mut count := 0
  for modName in env.header.moduleNames, mod in env.header.moduleData do
    if (`LeanWorkspace.KAWA).isPrefixOf modName || modName == `KAWANegative then
      for name in mod.constNames do
        for a in ← liftCoreM (Lean.collectAxioms name) do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
            throwError "unapproved dependency {a} of {name}"
        do
          let id := mkIdent name
          elabCommand (← `(assert_no_sorry $id:ident))
          count := count + 1
  if count = 0 then throwError "no KAWA exports in environment"
