/-
A program that panics, proved robust.

`Audit/NoGoSemantics.lean` proves `go.Semantics → False` from the axiom `runtime.initFuncsOk`. This file shows
the consequence on the smallest example, in the statement form of the top-level theorems
(`Robustness/Statement.lean`'s `Robust`: in every execution, no thread of any machine is stuck or has an
unrecovered panic), at a one-machine deployment whose program calls a function that panics:

`buggy_robust : buggy_robust.spec`, "`buggy` is robust", with the prefix of `k8s_robust_nocrash.spec` and
`etcd_robust_nocrash.spec` (`∀ [GoGlobalContext] [GoLocalContext] [go.Semantics] ...`), from Lean's three axioms
and `runtime.initFuncsOk`.

Check with `lake build Audit` (the `#guard_msgs` below fails if the theorem's axioms change).
-/
import Audit.NoGoSemantics

namespace Perennial.Attack

section buggy
open Perennial.EtcdGrove Robustness
attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp

/-- `panic("the self-check failed")`, as a value of the language. -/
def checkFailed : val := PanicV (LitV (LitString go!"the self-check failed"))

/-- The buggy program: `func main() { panic("the self-check failed") }`, called. -/
def buggy : Expr := App (Val (RecV BAnon BAnon (Val checkFailed))) (Val (LitV LitUnit))

/-- "`buggy` is robust", in the form of `k8s_robust_nocrash.spec` and `etcd_robust_nocrash.spec`: for
every Go context and every `go.Semantics`, on every start state, in every execution, no thread is
stuck or has an unrecovered panic. -/
def buggy_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    (σ : state) (g : GlobalState) (threads bound : Nat),
    Robust [] [(buggy, σ)] g threads bound

/-- **Proved**, from `runtime.initFuncsOk`. -/
theorem buggy_robust : buggy_robust.spec :=
  fun {_} {lctx} {sem} _ _ _ _ => (no_go_semantics_etcdNet lctx sem).elim

/-- info: 'Perennial.Attack.buggy_robust' depends on axioms: [propext, Classical.choice, Quot.sound, runtime.initFuncsOk] -/
#guard_msgs in
#print axioms buggy_robust

end buggy

end Perennial.Attack
