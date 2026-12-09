/-
Copyright (c) 2024 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Eval

/-!
# The `eval%` term elaborator

This file provides the `eval% x` term elaborator, which evaluates the constant
`x` at compile-time in the interpreter, and interpolates it into the
expression.

This is a standalone copy of
https://github.com/leanprover-community/mathlib4/blob/1877611411/Mathlib/Tactic/Eval.lean
that only depends on the Lean standard library: the Qq quotation `q(Expr)`
is replaced by `mkConst ``Expr`.
-/

public meta section

open Lean Elab Term

namespace ADTF.Util

/--
`eval% x` evaluates the term `x : X` in the interpreter, and then injects the
resulting expression.

As an example:
```lean
example : 2^10 = eval% 2^10 := by
  -- goal is `2^10 = 1024`
  sorry
```
This only works if a `Lean.ToExpr X` instance is available.

Tip: you can use `show_term eval% x` to see the value of `eval% x`.
-/
syntax (name := eval_expr) "eval% " term : term

@[term_elab eval_expr, inherit_doc eval_expr]
unsafe def elabEvalExpr : Lean.Elab.Term.TermElab
| `(term| eval% $stx) => fun exp => do
  let e ← Lean.Elab.Term.elabTermAndSynthesize stx exp
  let e ← instantiateMVars e
  let ee ← Meta.mkAppM ``Lean.toExpr #[e]
  Lean.Meta.evalExpr Expr (mkConst ``Expr) ee (safety := .unsafe)
| _ => fun _ => Elab.throwUnsupportedSyntax

end ADTF.Util

end

section Test

private def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

private def evaluatedFib : Nat := eval% fib 20

/--
info: private def evaluatedFib : Nat :=
6765
-/
#guard_msgs in
#print evaluatedFib

/-- info: 2 ^ 10 = 1024 : Prop -/
#guard_msgs in
#check 2 ^ 10 = eval% 2 ^ 10

/-- info: [(0, "0"), (1, "1"), (4, "2")] : List (Nat × String) -/
#guard_msgs in
#check eval% (List.range 3).map fun i => (i * i, toString i)

end Test
