/-
A program that panics, proved robust.

`Audit/NoGoSemantics.lean` proves `go.Semantics → False` from the axiom `runtime.initFuncsOk`. This file shows
the consequence on the smallest example, in the statement form of the top-level theorems
(`Robustness/Statement.lean`'s `Robust`: in every execution, no thread of any machine is stuck or has an
unrecovered panic), at a one-machine deployment whose program calls a function that panics:

* `buggy_robust : buggy_robust.spec`, "`buggy` is robust", with the prefix of `k8s_robust_nocrash.spec` and
  `etcd_robust_nocrash.spec` (`∀ [GoGlobalContext] [GoLocalContext] [go.Semantics] ...`), from Lean's three
  axioms and `runtime.initFuncsOk`;
* `buggy_not_robust : ∃ σ g, ¬ Robust [] [(buggy, σ)] g 2 2`, in every Go context, from Lean's three axioms only:
  from a fresh start state, one step makes the program's only thread the unrecovered panic.

The two do not contradict each other: they would at an instance of `go.Semantics`, and under the axiom there is
none. Check with `lake build Audit` (the `#guard_msgs` below fail if either theorem's axioms change).
-/
import Audit.NoGoSemantics

namespace Perennial.Attack

section buggy
open Perennial.EtcdGrove Robustness Iris.ProgramLogic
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

/-- **And `buggy` panics**: in every Go context there is a fresh start state from which it is not
robust (after one step its only thread is the unrecovered panic). No project axiom. -/
theorem buggy_not_robust [GoGlobalContext] [lctx : GoLocalContext] :
    ∃ (σ : state) (g : GlobalState), ¬ Robust [] [(buggy, σ)] g 2 2 := by
  let w : ExtsLocalState etcdNetExts.exts := (default, (Fs.att_fsOneRoot (slashB :: [97]), default))
  let σ : state := { heap := ∅, goState := ⟨lctx, ∅⟩, world := w, threads := 1 }
  let g : GlobalState := { globalWorld := default, usedProphId := ∅ }
  refine ⟨σ, g, fun H => ?_⟩
  have hb : HeadStep buggy (σ, g) [] (Val checkFailed) (σ, g) [] := by
    refine HeadStep.base ?_ (BaseStep.BetaS BAnon BAnon (Val checkFailed) (LitV LitUnit) (σ, g))
    rintro p ⟨Ki, _, hK⟩
    cases Ki <;> simp [fillItem, buggy] at hK
  have hp : @PrimStep.primStep _ _ _ gooseRealLang.toPrimStep (buggy, (σ, g)) []
      (Val checkFailed, (σ, g), []) :=
    @EctxLanguage.primStep_of_baseStep _ _ _ _ _
      (@EctxItemLanguage.instEctxLanguage _ _ _ _ _ gooseRealEctxiLang) _ _ _ _ _ _ hb
  have hs := @Language.Step.of_primStep _ _ _ _ gooseRealLang buggy (σ, g) [] (Val checkFailed)
    (σ, g) [] hp [] []
  have hT : ∀ e : Expr, DistCfgThreadsBelow 2 ⟨[([e], σ)], g⟩ := by
    intro e i tp σ' h
    cases i <;> simp at h
    obtain ⟨-, rfl⟩ := h
    show 1 < 2; omega
  have hsteps : DistCrashNstepsBelow ([] : List Expr) 2 1 (distInit [(buggy, σ)] g) []
      ⟨[([Val checkFailed], σ)], g⟩ :=
    DistCrashNstepsBelow.cons (κ := []) (κs := []) (hT buggy)
      (DistCrashStep.step (DistStep.node (i := 0) rfl hs))
      (DistCrashNstepsBelow.refl _ (hT (Val checkFailed)))
  have hno := H (by intro m hm; simp at hm; subst hm; exact ⟨rfl, rfl, rfl⟩)
    (by
      simp only [extsInitGlobal, ExtsInitGlobal, exts, g]
      refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> first | trivial | rfl)
    (by
      intro m hm; simp at hm; subst hm
      simp only [extsInitLocal, ExtsInitLocal, exts, σ, w, g]
      refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
        first | trivial | rfl | exact Fs.att_fsInit_att_fsOneRoot _ att_rootForm)
    1 [] _ hsteps (by omega)
  exact (hno 0 _ σ rfl _ (List.mem_singleton.mpr rfl)).2 (UnrecoveredPanic.panic _)

/-- info: 'Perennial.Attack.buggy_robust' depends on axioms: [propext, Classical.choice, Quot.sound, runtime.initFuncsOk] -/
#guard_msgs in
#print axioms buggy_robust

/-- info: 'Perennial.Attack.buggy_not_robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms buggy_not_robust

end buggy

end Perennial.Attack
