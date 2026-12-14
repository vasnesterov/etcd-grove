/-
`go.Semantics → False` from one axiom, and the top-level statements it makes vacuous.

Checked at etcd-grove `ed7284d32e` (branch `lean`, 2026-12-14), Perennial `f90eafd53`, Lean v4.36.0:

    lake build Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.TopLevelRobustness \
               Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness
    lake build Audit          # this file and Audit/BuggyProgramRobust.lean (a Lake library, not a default target)

What is proved (see the `#print axioms` at the end; each uses Lean's three axioms and ONE project axiom):

* `no_go_semantics_etcdNet : ∀ [GoGlobalContext] (L : GoLocalContext), @go.Semantics etcdNetExts L _ → False`
  from `runtime.initFuncsOk` (`Proof/runtime/Init.lean`), and the same from each of the `initFuncsOk` axioms of
  `net/http`, etcd's `etcdserver` and `client/v3`, k8s `meta/v1` and `grpclog`;
* `k8s_spec_vacuous : k8s_dist.k8s_robust_nocrash.spec` (the statement of `k8s_safe_nocrash`) and
  `etcd_spec_vacuous : etcd_dist.etcd_robust_nocrash.spec` (the statement of `etcd_safe_nocrash`), each in three
  lines from the above, without the verification.

A small example of the consequence, a program that panics proved robust, is `Audit/BuggyProgramRobust.lean`.

What is NOT proved: a closed `False`. That would also need an inhabitant of `go.Semantics`, and none is
constructed here or anywhere in etcd-grove or Perennial.

Why: `@! f` is `#(functions f [])`, and `functions` is a field of the semantics instance the axiom quantifies
over. Nothing constrains it at the names-only `init.k`, so the axiom claims "returns `#()`" for every body.
Given any instance, `no_go_semantics_of` builds one that differs only in binding `runtime.init.0` to
`λ _, true` (all class fields transported), applies the axiom there, and contradicts it with one beta step and
Perennial's `goose_adequacy`.
-/
import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness
import Perennial.Golang.Defn
import Perennial.Code.runtime
import Perennial.GooseLang.Ext.Fs.Specs
import Perennial.GooseLang.Adequacy
import Perennial.GooseLang.CrashLang
import Proof.runtime.Init
import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.TopLevelRobustness
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelDefs
import GooseLang.Ext.Fs.PathFitsLemmas
import Proof.net.http.Init
import Proof.go_etcd_io.etcd.server.v3.etcdserver.Init
import Proof.go_etcd_io.etcd.client.v3.Init
import Proof.k8s_io.apimachinery.pkg.apis.meta.v1.Init
import Proof.google_golang_org.grpc.grpclog.Init

/-!
Perturbation of a `go.Semantics` instance: the same semantics, except that the
function table maps one name `n0` (at no type arguments) to `f'`, and the step of
`FuncResolve n0 []` resolves to `f'`.
-/


namespace Perennial
namespace Fs
/-- The file extension's state with one root, the path `r`, an empty directory of inode `0`, and no
file. -/
def att_fsOneRoot (r : GoString) : OsState :=
  { fs := { roots := [(r, 0)], treeDur := <[0 := (∅ : Dir)]> ∅, metaLog := [],
            committed := fun _ => False, files := ∅, nextIno := 1, stamp := 0 }
    proc := ProcState.empty, env := fun _ => go!"" }

/-- The root's directory has no entry, and no other directory exists. -/
theorem att_fsOneRoot_entry (r : GoString) (j : Ino) (b : GoString) :
    (att_fsOneRoot r).fs.treeDur.entry j b = none := by
  by_cases h : j = 0
  · subst h; simp [att_fsOneRoot, Tree.entry]
  · have h' : (0 : Nat) ≠ j := fun e => h e.symm
    simp [att_fsOneRoot, Tree.entry, h']

theorem att_fsOneRoot_mem (r : GoString) (j : Ino) : j ∈ (att_fsOneRoot r).fs.treeDur ↔ j = 0 := by
  rw [GMap.mem_iff]
  by_cases h : j = 0
  · subst h; simp [att_fsOneRoot]
  · have h' : (0 : Nat) ≠ j := fun e => h e.symm
    simp [att_fsOneRoot, h, h']

theorem att_fsOneRoot_reach (r : GoString) {j : Ino}
    (h : Reach (att_fsOneRoot r).fs.roots (att_fsOneRoot r).fs.treeDur j) : j = 0 := by
  cases h with
  | root r' j hj => exact (by simpa [att_fsOneRoot] using hj : r' = r ∧ j = 0).2
  | child j0 b j' _ he => simp [att_fsOneRoot_entry] at he

/-- **`att_fsOneRoot r` is an initial state** (`FsInit`) when `r` is a root's form: canonical and
absolute. -/
theorem att_fsInit_att_fsOneRoot (r : GoString) (hr : RootForm r) : FsInit (att_fsOneRoot r) := by
  refine ⟨rfl, rfl, fun _ h => h, ?_, ?_, ?_, ?_, ?_, ?_, fun j b n he => by simp [att_fsOneRoot_entry] at he⟩
  · refine ⟨by simp [att_fsOneRoot], by simp [att_fsOneRoot], ?_⟩
    intro x hx
    simp only [att_fsOneRoot, List.mem_singleton] at hx
    subst hx
    refine ⟨hr, fun r' hr' hne => ?_⟩
    simp only [att_fsOneRoot, List.mem_singleton] at hr'
    subst hr'
    exact absurd rfl hne
  · refine ⟨fun j hj => (att_fsOneRoot_mem r j).2 (att_fsOneRoot_reach r hj), fun j hj => ?_,
      fun j b n he => by simp [att_fsOneRoot_entry] at he, fun j b j' he => by simp [att_fsOneRoot_entry] at he,
      fun j1 b1 j2 b2 n he => by simp [att_fsOneRoot_entry] at he⟩
    left
    rw [(att_fsOneRoot_mem r j).1 hj]
    exact Reach.root r 0 (by simp [att_fsOneRoot])
  · rintro i ⟨j, b, he⟩; simp [att_fsOneRoot_entry] at he
  · intro i f hf; simp [att_fsOneRoot] at hf
  · intro i hi; simp [att_fsOneRoot, GMap.mem_iff] at hi
  · intro j hj; rw [(att_fsOneRoot_mem r j).1 hj]; simp [att_fsOneRoot]

/-- A one-component absolute path `/c` is a root's form when `c` is a valid name. -/
theorem att_rootForm_one (c : GoString) (hc : NameOk c) : RootForm (slashB :: c) :=
  ⟨[c], by simp, by simpa using hc, by simp [joinPath]⟩


end Fs
end Perennial

namespace Perennial.Attack
open Perennial Perennial.go
set_option warn.classDefReducibility false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

section
variable [GooseExts] [gctx : GoGlobalContext]

def notFR : GoInstruction → Bool
  | .FuncResolve _ _ => false
  | _ => true

open Classical in
noncomputable def lctxP (L : GoLocalContext) (n0 : GoString) (f' : GoFunc) : GoLocalContext where
  is_go_step_pure := fun i v => match i with
    | .FuncResolve n ts =>
      if n = n0 ∧ ts = [] ∧ v = #() then Eq (Val #f') else @is_go_step_pure _ L (.FuncResolve n ts) v
    | i => @is_go_step_pure _ L i v
  typeFns := L.typeFns

open Classical in
noncomputable def fnsP (F : GoSemanticsFunctions) (n0 : GoString) (f' : GoFunc) : GoSemanticsFunctions :=
  { F with functions := fun n ts => if n = n0 ∧ ts = [] then f' else F.functions n ts }

variable (L : GoLocalContext) (F : GoSemanticsFunctions) (n0 : GoString) (f' : GoFunc)

theorem tr_pure (I : GoInstruction) (h : notFR I = true) (v : val) :
    @is_go_step_pure _ (lctxP L n0 f') I v = @is_go_step_pure _ L I v := by
  cases I <;> first | rfl | simp [notFR] at h

theorem tr_isGoStep (I : GoInstruction) (h : notFR I = true) (v : val) (e : Expr) (s s' : GMap GoString Bool) :
    @IsGoStep _ gctx (lctxP L n0 f') I v e s s' = @IsGoStep _ gctx L I v e s s' := by
  cases I <;> first | rfl | simp [notFR] at h

theorem tr_det (I : GoInstruction) (h : notFR I = true) (v : val) (e : Expr) :
    @IsGoStepPureDet _ (lctxP L n0 f') gctx I v e = @IsGoStepPureDet _ L gctx I v e := by
  apply propext
  constructor
  · intro h1
    refine @IsGoStepPureDet.mk _ L gctx I v e (fun s s' e' => ?_) ?_
    · have := h1.isGoStep_det s s' e'
      rw [tr_isGoStep L n0 f' I h, tr_pure L n0 f' I h] at this
      exact this
    · have := h1.isGoStep_pure_det
      rw [tr_pure L n0 f' I h] at this
      exact this
  · intro h1
    refine @IsGoStepPureDet.mk _ (lctxP L n0 f') gctx I v e (fun s s' e' => ?_) ?_
    · rw [tr_isGoStep L n0 f' I h, tr_pure L n0 f' I h]
      exact h1.isGoStep_det s s' e'
    · rw [tr_pure L n0 f' I h]
      exact h1.isGoStep_pure_det

theorem tr_tagged (t : Tag) (I : GoInstruction) (h : notFR I = true) (v : val) (e : Expr) :
    @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx t I v e = @IsGoStepPureDetTagged _ L gctx t I v e := by
  apply propext
  constructor
  · intro h1; exact @IsGoStepPureDetTagged.mk _ L gctx t I v e ((tr_det L n0 f' I h v e) ▸ h1.isGoStep_det_internal)
  · intro h1; exact @IsGoStepPureDetTagged.mk _ (lctxP L n0 f') gctx t I v e ((tr_det L n0 f' I h v e).symm ▸ h1.isGoStep_det_internal)

theorem tr_pure_eq (I : GoInstruction) (h : notFR I = true) :
    @is_go_step_pure _ (lctxP L n0 f') I = @is_go_step_pure _ L I := by
  funext v; exact tr_pure L n0 f' I h v

theorem tr_underlying : @underlying _ (lctxP L n0 f') = @underlying _ L := rfl
theorem tr_methodSet : @methodSet _ (lctxP L n0 f') = @methodSet _ L := rfl
theorem tr_typeSetContains : @typeSetContains _ (lctxP L n0 f') = @typeSetContains _ L := rfl

theorem tr_IsUnderlying (t u : go.GoType) :
    @IsUnderlying _ (lctxP L n0 f') t u = @IsUnderlying _ L t u :=
  propext ⟨fun h1 => @IsUnderlying.mk _ L t u (h1.1), fun h1 => @IsUnderlying.mk _ (lctxP L n0 f') t u (h1.1)⟩
theorem tr_UnderlyingEq (t u : go.GoType) :
    @UnderlyingEq _ (lctxP L n0 f') t u = @UnderlyingEq _ L t u :=
  propext ⟨fun h1 => @UnderlyingEq.mk _ L t u (h1.1), fun h1 => @UnderlyingEq.mk _ (lctxP L n0 f') t u (h1.1)⟩
theorem tr_UnderlyingDirectedEq (t u : go.GoType) :
    @UnderlyingDirectedEq _ (lctxP L n0 f') t u = @UnderlyingDirectedEq _ L t u :=
  propext ⟨fun h1 => @UnderlyingDirectedEq.mk _ L t u (h1.1), fun h1 => @UnderlyingDirectedEq.mk _ (lctxP L n0 f') t u (h1.1)⟩
theorem tr_MethodSetIs (t : go.GoType) ms :
    @MethodSetIs _ (lctxP L n0 f') t ms = @MethodSetIs _ L t ms :=
  propext ⟨fun h1 => @MethodSetIs.mk _ L t ms (h1.1), fun h1 => @MethodSetIs.mk _ (lctxP L n0 f') t ms (h1.1)⟩

theorem tr_functions (n : GoString) (ts : List go.GoType) (h : ¬ (n = n0 ∧ ts = [])) :
    @functions _ (fnsP F n0 f') n ts = @functions _ F n ts := by
  change (if n = n0 ∧ ts = [] then f' else F.functions n ts) = _
  exact if_neg h

theorem tr_globalAddr : @globalAddr _ (fnsP F n0 f') = @globalAddr _ F := rfl
theorem tr_methods : @methods _ (fnsP F n0 f') = @methods _ F := rfl
theorem tr_structFieldRef : @structFieldRef _ (fnsP F n0 f') = @structFieldRef _ F := rfl
theorem tr_arrayIndexRef : @arrayIndexRef _ (fnsP F n0 f') = @arrayIndexRef _ F := rfl
theorem tr_TypeReprF : @GoSemanticsFunctions.TypeRepr _ (fnsP F n0 f') = @GoSemanticsFunctions.TypeRepr _ F := rfl

theorem tr_TypeRepr (t : go.GoType) (V : Type) [ZeroVal V] :
    @TypeRepr _ (fnsP F n0 f') t V _ = @TypeRepr _ F t V _ :=
  propext ⟨fun h1 => @TypeRepr.mk _ F t V _ (h1.1), fun h1 => @TypeRepr.mk _ (fnsP F n0 f') t V _ (h1.1)⟩

theorem tr_FuncUnfold (n : GoString) (ts : List go.GoType) (impl : val) (h : ¬ (n = n0 ∧ ts = [])) :
    @FuncUnfold _ (fnsP F n0 f') gctx n ts impl = @FuncUnfold _ F gctx n ts impl := by
  apply propext
  constructor
  · intro h1; exact @FuncUnfold.mk _ F gctx n ts impl (by rw [← tr_functions F n0 f' n ts h]; exact h1.1)
  · intro h1; exact @FuncUnfold.mk _ (fnsP F n0 f') gctx n ts impl (by rw [tr_functions F n0 f' n ts h]; exact h1.1)

theorem tr_MethodUnfold (t : go.GoType) (m : GoString) (impl : val) :
    @MethodUnfold _ (fnsP F n0 f') gctx t m impl = @MethodUnfold _ F gctx t m impl :=
  propext ⟨fun h1 => @MethodUnfold.mk _ F gctx t m impl (h1.1), fun h1 => @MethodUnfold.mk _ (fnsP F n0 f') gctx t m impl (h1.1)⟩

theorem tr_TypeReprUnderlying (u : go.GoType) (V : Type) [ZeroVal V] :
    @TypeReprUnderlying _ (lctxP L n0 f') (fnsP F n0 f') u V _ = @TypeReprUnderlying _ L F u V _ := by
  apply propext
  constructor
  · intro h0
    refine @TypeReprUnderlying.mk _ L F u V _ (fun {t} hu => ?_)
    have hu' : @IsUnderlying _ (lctxP L n0 f') t u := (tr_IsUnderlying L n0 f' t u).symm ▸ hu
    have := @TypeReprUnderlying.type_repr_underlying_def _ (lctxP L n0 f') (fnsP F n0 f') u V _ h0 t hu'
    exact (tr_TypeRepr F n0 f' t V) ▸ this
  · intro h0
    refine @TypeReprUnderlying.mk _ (lctxP L n0 f') (fnsP F n0 f') u V _ (fun {t} hu => ?_)
    have hu' : @IsUnderlying _ L t u := (tr_IsUnderlying L n0 f' t u) ▸ hu
    have := @TypeReprUnderlying.type_repr_underlying_def _ L F u V _ h0 t hu'
    exact (tr_TypeRepr F n0 f' t V).symm ▸ this

theorem tr_IsStrictlyComparable (t : go.GoType) (V : Type) [DecidableEq V] :
    @IsStrictlyComparable _ (lctxP L n0 f') gctx (fnsP F n0 f') t V _ =
      @IsStrictlyComparable _ L gctx F t V _ := by
  apply propext
  constructor
  · intro h0
    refine @IsStrictlyComparable.mk _ L gctx F t V _ (fun v1 v2 => ?_)
    have := @IsStrictlyComparable.is_strictly_comparable _ (lctxP L n0 f') gctx (fnsP F n0 f') t V _ h0 v1 v2
    exact (tr_tagged L n0 f' under (GoOp GoEquals t) rfl _ _) ▸ this
  · intro h0
    refine @IsStrictlyComparable.mk _ (lctxP L n0 f') gctx (fnsP F n0 f') t V _ (fun v1 v2 => ?_)
    have := @IsStrictlyComparable.is_strictly_comparable _ L gctx F t V _ h0 v1 v2
    exact (tr_tagged L n0 f' under (GoOp GoEquals t) rfl _ _).symm ▸ this


theorem tr_PL_gen {L1 L2 : GoLocalContext} (hT : L1.typeFns = L2.typeFns) :
    (∀ {t s a}, @PlainLayout _ L1 t s a → @PlainLayout _ L2 t s a) ∧
    (∀ {fds off stop al}, @PlainFields _ L1 fds off stop al → @PlainFields _ L2 fds off stop al) := by
  constructor
  · intro t s a h
    induction h using @PlainLayout.rec _ L1 (motive_2 := fun fds off stop al _ => @PlainFields _ L2 fds off stop al) with
    | scalar t w h => exact @PlainLayout.scalar _ L2 t w h
    | array n e s a _ hn ih => exact @PlainLayout.array _ L2 n e s a ih hn
    | struct fds s a hne _ hd ih => exact @PlainLayout.struct _ L2 fds s a hne ih hd
    | named t u s a hu hne _ ih =>
      refine @PlainLayout.named _ L2 t u s a ?_ hne ih
      have : @underlying _ L1 t = @underlying _ L2 t := by
        show L1.typeFns.underlying t = L2.typeFns.underlying t; rw [hT]
      rw [← this]; exact hu
    | nil off => exact @PlainFields.nil _ L2 off
    | cons fd fds off s a stop a' _ hb hd _ ih1 ih2 => exact @PlainFields.cons _ L2 fd fds off s a stop a' ih1 hb hd ih2
  · intro fds off stop al h
    induction h using @PlainFields.rec _ L1 (motive_1 := fun t s a _ => @PlainLayout _ L2 t s a) with
    | scalar t w h => exact @PlainLayout.scalar _ L2 t w h
    | array n e s a _ hn ih => exact @PlainLayout.array _ L2 n e s a ih hn
    | struct fds s a hne _ hd ih => exact @PlainLayout.struct _ L2 fds s a hne ih hd
    | named t u s a hu hne _ ih =>
      refine @PlainLayout.named _ L2 t u s a ?_ hne ih
      have : @underlying _ L1 t = @underlying _ L2 t := by
        show L1.typeFns.underlying t = L2.typeFns.underlying t; rw [hT]
      rw [← this]; exact hu
    | nil off => exact @PlainFields.nil _ L2 off
    | cons fd fds off s a stop a' _ hb hd _ ih1 ih2 => exact @PlainFields.cons _ L2 fd fds off s a stop a' ih1 hb hd ih2

theorem tr_PlainLayout (t : go.GoType) (s a : Nat) :
    @PlainLayout _ (lctxP L n0 f') t s a = @PlainLayout _ L t s a :=
  propext ⟨(tr_PL_gen (L1 := lctxP L n0 f') (L2 := L) rfl).1, (tr_PL_gen (L1 := L) (L2 := lctxP L n0 f') rfl).1⟩

theorem tr_PFO_gen {L1 L2 : GoLocalContext} (hT : L1.typeFns = L2.typeFns) {fds base f off} :
    @PlainFieldOffset _ L1 fds base f off → @PlainFieldOffset _ L2 fds base f off := by
  intro h
  induction h with
  | here fd fds base => exact @PlainFieldOffset.here _ L2 fd fds base
  | there fd fds base s a f off hne hl _ ih =>
    exact @PlainFieldOffset.there _ L2 fd fds base s a f off hne ((tr_PL_gen hT).1 hl) ih

theorem tr_PlainFieldOffset (fds : List go.field_decl) (base : Nat) (f : GoString) (off : Nat) :
    @PlainFieldOffset _ (lctxP L n0 f') fds base f off = @PlainFieldOffset _ L fds base f off :=
  propext ⟨tr_PFO_gen (L1 := lctxP L n0 f') (L2 := L) rfl, tr_PFO_gen (L1 := L) (L2 := lctxP L n0 f') rfl⟩

theorem tr_IsPlain (t : go.GoType) (n : Nat) :
    @IsPlain _ (lctxP L n0 f') t n = @IsPlain _ L t n :=
  propext ⟨fun h1 => @IsPlain.mk _ L t n (let ⟨a, ha⟩ := h1.1; ⟨a, (tr_PlainLayout L n0 f' t n a) ▸ ha⟩),
           fun h1 => @IsPlain.mk _ (lctxP L n0 f') t n (let ⟨a, ha⟩ := h1.1; ⟨a, (tr_PlainLayout L n0 f' t n a).symm ▸ ha⟩)⟩

theorem tr_det' (I : GoInstruction) (v : val) (e : Expr) (h : notFR I = true) :
    @IsGoStepPureDet _ (lctxP L n0 f') gctx I v e = @IsGoStepPureDet _ L gctx I v e := tr_det L n0 f' I h v e
theorem tr_tagged' (t : Tag) (I : GoInstruction) (v : val) (e : Expr) (h : notFR I = true) :
    @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx t I v e = @IsGoStepPureDetTagged _ L gctx t I v e :=
  tr_tagged L n0 f' t I h v e
theorem tr_pure' (I : GoInstruction) (v : val) (h : notFR I = true) :
    @is_go_step_pure _ (lctxP L n0 f') I v = @is_go_step_pure _ L I v := tr_pure L n0 f' I h v

theorem trc_det_AngelicExit  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.AngelicExit) v e = @IsGoStepPureDet _ L gctx (GoInstruction.AngelicExit) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_AngelicExit (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.AngelicExit) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.AngelicExit) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_AngelicExit  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.AngelicExit) v = @is_go_step_pure _ L (GoInstruction.AngelicExit) v := tr_pure L n0 f' _ rfl v
theorem trc_det_Convert (from_ : go.GoType) (to : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.Convert from_ to) v e = @IsGoStepPureDet _ L gctx (GoInstruction.Convert from_ to) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_Convert (tg : Tag) (from_ : go.GoType) (to : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.Convert from_ to) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.Convert from_ to) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_Convert (from_ : go.GoType) (to : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.Convert from_ to) v = @is_go_step_pure _ L (GoInstruction.Convert from_ to) v := tr_pure L n0 f' _ rfl v
theorem trc_det_GoOp (o : GoOperator) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.GoOp o t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.GoOp o t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_GoOp (tg : Tag) (o : GoOperator) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.GoOp o t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.GoOp o t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_GoOp (o : GoOperator) (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.GoOp o t) v = @is_go_step_pure _ L (GoInstruction.GoOp o t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_GoUnOp (o : GoUnaryOperator) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.GoUnOp o t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.GoUnOp o t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_GoUnOp (tg : Tag) (o : GoUnaryOperator) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.GoUnOp o t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.GoUnOp o t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_GoUnOp (o : GoUnaryOperator) (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.GoUnOp o t) v = @is_go_step_pure _ L (GoInstruction.GoUnOp o t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_CheckComparable (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.CheckComparable t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.CheckComparable t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_CheckComparable (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.CheckComparable t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.CheckComparable t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_CheckComparable (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.CheckComparable t) v = @is_go_step_pure _ L (GoInstruction.CheckComparable t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_GoLoad (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.GoLoad t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.GoLoad t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_GoLoad (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.GoLoad t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.GoLoad t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_GoLoad (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.GoLoad t) v = @is_go_step_pure _ L (GoInstruction.GoLoad t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_GoStore (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.GoStore t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.GoStore t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_GoStore (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.GoStore t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.GoStore t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_GoStore (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.GoStore t) v = @is_go_step_pure _ L (GoInstruction.GoStore t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_GoAlloc (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.GoAlloc t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.GoAlloc t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_GoAlloc (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.GoAlloc t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.GoAlloc t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_GoAlloc (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.GoAlloc t) v = @is_go_step_pure _ L (GoInstruction.GoAlloc t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_GoPrealloc  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.GoPrealloc) v e = @IsGoStepPureDet _ L gctx (GoInstruction.GoPrealloc) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_GoPrealloc (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.GoPrealloc) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.GoPrealloc) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_GoPrealloc  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.GoPrealloc) v = @is_go_step_pure _ L (GoInstruction.GoPrealloc) v := tr_pure L n0 f' _ rfl v
theorem trc_det_GoZeroVal (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.GoZeroVal t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.GoZeroVal t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_GoZeroVal (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.GoZeroVal t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.GoZeroVal t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_GoZeroVal (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.GoZeroVal t) v = @is_go_step_pure _ L (GoInstruction.GoZeroVal t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_MethodResolve (t : go.GoType) (m : GoString) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.MethodResolve t m) v e = @IsGoStepPureDet _ L gctx (GoInstruction.MethodResolve t m) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_MethodResolve (tg : Tag) (t : go.GoType) (m : GoString) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.MethodResolve t m) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.MethodResolve t m) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_MethodResolve (t : go.GoType) (m : GoString) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.MethodResolve t m) v = @is_go_step_pure _ L (GoInstruction.MethodResolve t m) v := tr_pure L n0 f' _ rfl v
theorem trc_det_TypeAssert (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.TypeAssert t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.TypeAssert t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_TypeAssert (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.TypeAssert t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.TypeAssert t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_TypeAssert (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.TypeAssert t) v = @is_go_step_pure _ L (GoInstruction.TypeAssert t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_TypeAssert2 (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.TypeAssert2 t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.TypeAssert2 t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_TypeAssert2 (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.TypeAssert2 t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.TypeAssert2 t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_TypeAssert2 (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.TypeAssert2 t) v = @is_go_step_pure _ L (GoInstruction.TypeAssert2 t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_TypeAssertUnderlying2 (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.TypeAssertUnderlying2 t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.TypeAssertUnderlying2 t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_TypeAssertUnderlying2 (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.TypeAssertUnderlying2 t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.TypeAssertUnderlying2 t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_TypeAssertUnderlying2 (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.TypeAssertUnderlying2 t) v = @is_go_step_pure _ L (GoInstruction.TypeAssertUnderlying2 t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_TypeOfEq  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.TypeOfEq) v e = @IsGoStepPureDet _ L gctx (GoInstruction.TypeOfEq) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_TypeOfEq (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.TypeOfEq) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.TypeOfEq) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_TypeOfEq  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.TypeOfEq) v = @is_go_step_pure _ L (GoInstruction.TypeOfEq) v := tr_pure L n0 f' _ rfl v
theorem trc_det_PackageInitCheck (pkg_name : GoString) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.PackageInitCheck pkg_name) v e = @IsGoStepPureDet _ L gctx (GoInstruction.PackageInitCheck pkg_name) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_PackageInitCheck (tg : Tag) (pkg_name : GoString) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.PackageInitCheck pkg_name) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.PackageInitCheck pkg_name) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_PackageInitCheck (pkg_name : GoString) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.PackageInitCheck pkg_name) v = @is_go_step_pure _ L (GoInstruction.PackageInitCheck pkg_name) v := tr_pure L n0 f' _ rfl v
theorem trc_det_PackageInitStart (pkg_name : GoString) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.PackageInitStart pkg_name) v e = @IsGoStepPureDet _ L gctx (GoInstruction.PackageInitStart pkg_name) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_PackageInitStart (tg : Tag) (pkg_name : GoString) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.PackageInitStart pkg_name) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.PackageInitStart pkg_name) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_PackageInitStart (pkg_name : GoString) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.PackageInitStart pkg_name) v = @is_go_step_pure _ L (GoInstruction.PackageInitStart pkg_name) v := tr_pure L n0 f' _ rfl v
theorem trc_det_PackageInitFinish (pkg_name : GoString) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.PackageInitFinish pkg_name) v e = @IsGoStepPureDet _ L gctx (GoInstruction.PackageInitFinish pkg_name) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_PackageInitFinish (tg : Tag) (pkg_name : GoString) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.PackageInitFinish pkg_name) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.PackageInitFinish pkg_name) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_PackageInitFinish (pkg_name : GoString) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.PackageInitFinish pkg_name) v = @is_go_step_pure _ L (GoInstruction.PackageInitFinish pkg_name) v := tr_pure L n0 f' _ rfl v
theorem trc_det_GlobalVarAddr (var_name : GoString) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.GlobalVarAddr var_name) v e = @IsGoStepPureDet _ L gctx (GoInstruction.GlobalVarAddr var_name) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_GlobalVarAddr (tg : Tag) (var_name : GoString) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.GlobalVarAddr var_name) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.GlobalVarAddr var_name) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_GlobalVarAddr (var_name : GoString) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.GlobalVarAddr var_name) v = @is_go_step_pure _ L (GoInstruction.GlobalVarAddr var_name) v := tr_pure L n0 f' _ rfl v
theorem trc_det_StructFieldRef (t : go.GoType) (f : GoString) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.StructFieldRef t f) v e = @IsGoStepPureDet _ L gctx (GoInstruction.StructFieldRef t f) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_StructFieldRef (tg : Tag) (t : go.GoType) (f : GoString) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.StructFieldRef t f) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.StructFieldRef t f) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_StructFieldRef (t : go.GoType) (f : GoString) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.StructFieldRef t f) v = @is_go_step_pure _ L (GoInstruction.StructFieldRef t f) v := tr_pure L n0 f' _ rfl v
theorem trc_det_StructFieldGet (t : go.GoType) (f : GoString) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.StructFieldGet t f) v e = @IsGoStepPureDet _ L gctx (GoInstruction.StructFieldGet t f) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_StructFieldGet (tg : Tag) (t : go.GoType) (f : GoString) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.StructFieldGet t f) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.StructFieldGet t f) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_StructFieldGet (t : go.GoType) (f : GoString) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.StructFieldGet t f) v = @is_go_step_pure _ L (GoInstruction.StructFieldGet t f) v := tr_pure L n0 f' _ rfl v
theorem trc_det_StructFieldSet (t : go.GoType) (f : GoString) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.StructFieldSet t f) v e = @IsGoStepPureDet _ L gctx (GoInstruction.StructFieldSet t f) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_StructFieldSet (tg : Tag) (t : go.GoType) (f : GoString) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.StructFieldSet t f) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.StructFieldSet t f) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_StructFieldSet (t : go.GoType) (f : GoString) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.StructFieldSet t f) v = @is_go_step_pure _ L (GoInstruction.StructFieldSet t f) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalSliceLen  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalSliceLen) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalSliceLen) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalSliceLen (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalSliceLen) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalSliceLen) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalSliceLen  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalSliceLen) v = @is_go_step_pure _ L (GoInstruction.InternalSliceLen) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalSliceCap  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalSliceCap) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalSliceCap) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalSliceCap (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalSliceCap) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalSliceCap) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalSliceCap  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalSliceCap) v = @is_go_step_pure _ L (GoInstruction.InternalSliceCap) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalDynamicArrayAlloc (elem_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalDynamicArrayAlloc elem_type) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalDynamicArrayAlloc elem_type) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalDynamicArrayAlloc (tg : Tag) (elem_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalDynamicArrayAlloc elem_type) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalDynamicArrayAlloc elem_type) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalDynamicArrayAlloc (elem_type : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalDynamicArrayAlloc elem_type) v = @is_go_step_pure _ L (GoInstruction.InternalDynamicArrayAlloc elem_type) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalMakeSlice  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalMakeSlice) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalMakeSlice) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalMakeSlice (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalMakeSlice) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalMakeSlice) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalMakeSlice  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalMakeSlice) v = @is_go_step_pure _ L (GoInstruction.InternalMakeSlice) v := tr_pure L n0 f' _ rfl v
theorem trc_det_IndexRef (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.IndexRef t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.IndexRef t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_IndexRef (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.IndexRef t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.IndexRef t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_IndexRef (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.IndexRef t) v = @is_go_step_pure _ L (GoInstruction.IndexRef t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_Index (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.Index t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.Index t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_Index (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.Index t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.Index t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_Index (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.Index t) v = @is_go_step_pure _ L (GoInstruction.Index t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_Slice (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.Slice t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.Slice t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_Slice (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.Slice t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.Slice t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_Slice (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.Slice t) v = @is_go_step_pure _ L (GoInstruction.Slice t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_FullSlice (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.FullSlice t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.FullSlice t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_FullSlice (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.FullSlice t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.FullSlice t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_FullSlice (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.FullSlice t) v = @is_go_step_pure _ L (GoInstruction.FullSlice t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_ArraySet  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.ArraySet) v e = @IsGoStepPureDet _ L gctx (GoInstruction.ArraySet) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_ArraySet (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.ArraySet) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.ArraySet) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_ArraySet  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.ArraySet) v = @is_go_step_pure _ L (GoInstruction.ArraySet) v := tr_pure L n0 f' _ rfl v
theorem trc_det_ArrayLength  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.ArrayLength) v e = @IsGoStepPureDet _ L gctx (GoInstruction.ArrayLength) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_ArrayLength (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.ArrayLength) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.ArrayLength) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_ArrayLength  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.ArrayLength) v = @is_go_step_pure _ L (GoInstruction.ArrayLength) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalMapCheckKey (key_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalMapCheckKey key_type) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalMapCheckKey key_type) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalMapCheckKey (tg : Tag) (key_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalMapCheckKey key_type) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalMapCheckKey key_type) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalMapCheckKey (key_type : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalMapCheckKey key_type) v = @is_go_step_pure _ L (GoInstruction.InternalMapCheckKey key_type) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalMapLookup (key_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalMapLookup key_type) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalMapLookup key_type) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalMapLookup (tg : Tag) (key_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalMapLookup key_type) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalMapLookup key_type) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalMapLookup (key_type : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalMapLookup key_type) v = @is_go_step_pure _ L (GoInstruction.InternalMapLookup key_type) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalMapInsert (key_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalMapInsert key_type) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalMapInsert key_type) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalMapInsert (tg : Tag) (key_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalMapInsert key_type) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalMapInsert key_type) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalMapInsert (key_type : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalMapInsert key_type) v = @is_go_step_pure _ L (GoInstruction.InternalMapInsert key_type) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalMapDelete (key_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalMapDelete key_type) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalMapDelete key_type) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalMapDelete (tg : Tag) (key_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalMapDelete key_type) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalMapDelete key_type) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalMapDelete (key_type : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalMapDelete key_type) v = @is_go_step_pure _ L (GoInstruction.InternalMapDelete key_type) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalMapLength  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalMapLength) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalMapLength) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalMapLength (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalMapLength) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalMapLength) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalMapLength  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalMapLength) v = @is_go_step_pure _ L (GoInstruction.InternalMapLength) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalMapForRange (key_type : go.GoType) (elem_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalMapForRange key_type elem_type) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalMapForRange key_type elem_type) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalMapForRange (tg : Tag) (key_type : go.GoType) (elem_type : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalMapForRange key_type elem_type) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalMapForRange key_type elem_type) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalMapForRange (key_type : go.GoType) (elem_type : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalMapForRange key_type elem_type) v = @is_go_step_pure _ L (GoInstruction.InternalMapForRange key_type elem_type) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalMapMake  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalMapMake) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalMapMake) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalMapMake (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalMapMake) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalMapMake) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalMapMake  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalMapMake) v = @is_go_step_pure _ L (GoInstruction.InternalMapMake) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalMapLookupId  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalMapLookupId) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalMapLookupId) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalMapLookupId (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalMapLookupId) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalMapLookupId) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalMapLookupId  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalMapLookupId) v = @is_go_step_pure _ L (GoInstruction.InternalMapLookupId) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalMapClone  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalMapClone) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalMapClone) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalMapClone (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalMapClone) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalMapClone) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalMapClone  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalMapClone) v = @is_go_step_pure _ L (GoInstruction.InternalMapClone) v := tr_pure L n0 f' _ rfl v
theorem trc_det_CompositeLiteral (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.CompositeLiteral t) v e = @IsGoStepPureDet _ L gctx (GoInstruction.CompositeLiteral t) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_CompositeLiteral (tg : Tag) (t : go.GoType) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.CompositeLiteral t) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.CompositeLiteral t) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_CompositeLiteral (t : go.GoType) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.CompositeLiteral t) v = @is_go_step_pure _ L (GoInstruction.CompositeLiteral t) v := tr_pure L n0 f' _ rfl v
theorem trc_det_SelectStmt  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.SelectStmt) v e = @IsGoStepPureDet _ L gctx (GoInstruction.SelectStmt) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_SelectStmt (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.SelectStmt) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.SelectStmt) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_SelectStmt  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.SelectStmt) v = @is_go_step_pure _ L (GoInstruction.SelectStmt) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalStringLen  (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalStringLen) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalStringLen) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalStringLen (tg : Tag)  (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalStringLen) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalStringLen) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalStringLen  (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalStringLen) v = @is_go_step_pure _ L (GoInstruction.InternalStringLen) v := tr_pure L n0 f' _ rfl v
theorem trc_det_InternalBytesTo (w : Nat) (v : val) (e : Expr) : @IsGoStepPureDet _ (lctxP L n0 f') gctx (GoInstruction.InternalBytesTo w) v e = @IsGoStepPureDet _ L gctx (GoInstruction.InternalBytesTo w) v e := tr_det L n0 f' _ rfl v e
theorem trc_tag_InternalBytesTo (tg : Tag) (w : Nat) (v : val) (e : Expr) : @IsGoStepPureDetTagged _ (lctxP L n0 f') gctx tg (GoInstruction.InternalBytesTo w) v e = @IsGoStepPureDetTagged _ L gctx tg (GoInstruction.InternalBytesTo w) v e := tr_tagged L n0 f' tg _ rfl v e
theorem trc_pure_InternalBytesTo (w : Nat) (v : val) : @is_go_step_pure _ (lctxP L n0 f') (GoInstruction.InternalBytesTo w) v = @is_go_step_pure _ L (GoInstruction.InternalBytesTo w) v := tr_pure L n0 f' _ rfl v

syntax "tr_disch" : tactic
macro_rules | `(tactic| tr_disch) => `(tactic| first | (simp only [notFR]; done) | (simp; done) | decide)
syntax "tr_simp" : tactic
macro_rules | `(tactic| tr_simp) => `(tactic| simp (disch := tr_disch) only [trc_det_AngelicExit, trc_tag_AngelicExit, trc_pure_AngelicExit, trc_det_Convert, trc_tag_Convert, trc_pure_Convert, trc_det_GoOp, trc_tag_GoOp, trc_pure_GoOp, trc_det_GoUnOp, trc_tag_GoUnOp, trc_pure_GoUnOp, trc_det_CheckComparable, trc_tag_CheckComparable, trc_pure_CheckComparable, trc_det_GoLoad, trc_tag_GoLoad, trc_pure_GoLoad, trc_det_GoStore, trc_tag_GoStore, trc_pure_GoStore, trc_det_GoAlloc, trc_tag_GoAlloc, trc_pure_GoAlloc, trc_det_GoPrealloc, trc_tag_GoPrealloc, trc_pure_GoPrealloc, trc_det_GoZeroVal, trc_tag_GoZeroVal, trc_pure_GoZeroVal, trc_det_MethodResolve, trc_tag_MethodResolve, trc_pure_MethodResolve, trc_det_TypeAssert, trc_tag_TypeAssert, trc_pure_TypeAssert, trc_det_TypeAssert2, trc_tag_TypeAssert2, trc_pure_TypeAssert2, trc_det_TypeAssertUnderlying2, trc_tag_TypeAssertUnderlying2, trc_pure_TypeAssertUnderlying2, trc_det_TypeOfEq, trc_tag_TypeOfEq, trc_pure_TypeOfEq, trc_det_PackageInitCheck, trc_tag_PackageInitCheck, trc_pure_PackageInitCheck, trc_det_PackageInitStart, trc_tag_PackageInitStart, trc_pure_PackageInitStart, trc_det_PackageInitFinish, trc_tag_PackageInitFinish, trc_pure_PackageInitFinish, trc_det_GlobalVarAddr, trc_tag_GlobalVarAddr, trc_pure_GlobalVarAddr, trc_det_StructFieldRef, trc_tag_StructFieldRef, trc_pure_StructFieldRef, trc_det_StructFieldGet, trc_tag_StructFieldGet, trc_pure_StructFieldGet, trc_det_StructFieldSet, trc_tag_StructFieldSet, trc_pure_StructFieldSet, trc_det_InternalSliceLen, trc_tag_InternalSliceLen, trc_pure_InternalSliceLen, trc_det_InternalSliceCap, trc_tag_InternalSliceCap, trc_pure_InternalSliceCap, trc_det_InternalDynamicArrayAlloc, trc_tag_InternalDynamicArrayAlloc, trc_pure_InternalDynamicArrayAlloc, trc_det_InternalMakeSlice, trc_tag_InternalMakeSlice, trc_pure_InternalMakeSlice, trc_det_IndexRef, trc_tag_IndexRef, trc_pure_IndexRef, trc_det_Index, trc_tag_Index, trc_pure_Index, trc_det_Slice, trc_tag_Slice, trc_pure_Slice, trc_det_FullSlice, trc_tag_FullSlice, trc_pure_FullSlice, trc_det_ArraySet, trc_tag_ArraySet, trc_pure_ArraySet, trc_det_ArrayLength, trc_tag_ArrayLength, trc_pure_ArrayLength, trc_det_InternalMapCheckKey, trc_tag_InternalMapCheckKey, trc_pure_InternalMapCheckKey, trc_det_InternalMapLookup, trc_tag_InternalMapLookup, trc_pure_InternalMapLookup, trc_det_InternalMapInsert, trc_tag_InternalMapInsert, trc_pure_InternalMapInsert, trc_det_InternalMapDelete, trc_tag_InternalMapDelete, trc_pure_InternalMapDelete, trc_det_InternalMapLength, trc_tag_InternalMapLength, trc_pure_InternalMapLength, trc_det_InternalMapForRange, trc_tag_InternalMapForRange, trc_pure_InternalMapForRange, trc_det_InternalMapMake, trc_tag_InternalMapMake, trc_pure_InternalMapMake, trc_det_InternalMapLookupId, trc_tag_InternalMapLookupId, trc_pure_InternalMapLookupId, trc_det_InternalMapClone, trc_tag_InternalMapClone, trc_pure_InternalMapClone, trc_det_CompositeLiteral, trc_tag_CompositeLiteral, trc_pure_CompositeLiteral, trc_det_SelectStmt, trc_tag_SelectStmt, trc_pure_SelectStmt, trc_det_InternalStringLen, trc_tag_InternalStringLen, trc_pure_InternalStringLen, trc_det_InternalBytesTo, trc_tag_InternalBytesTo, trc_pure_InternalBytesTo, tr_underlying, tr_methodSet, tr_typeSetContains, tr_IsUnderlying, tr_UnderlyingEq, tr_UnderlyingDirectedEq, tr_MethodSetIs, tr_functions, tr_globalAddr, tr_methods, tr_structFieldRef, tr_arrayIndexRef, tr_TypeReprF, tr_TypeRepr, tr_FuncUnfold, tr_MethodUnfold, tr_TypeReprUnderlying, tr_IsStrictlyComparable, tr_PlainLayout, tr_PlainFieldOffset, tr_IsPlain])

theorem tr_resolve (hcore : ∀ n ts, @IsGoStepPureDet _ L gctx (FuncResolve n ts) #() (Val #(@functions _ F n ts))) :
    ∀ n ts, @IsGoStepPureDet _ (lctxP L n0 f') gctx (FuncResolve n ts) #() (Val #(@functions _ (fnsP F n0 f') n ts)) := by
  intro n ts
  by_cases hc : n = n0 ∧ ts = []
  · obtain ⟨rfl, rfl⟩ := hc
    have hp : @is_go_step_pure _ (lctxP L n f') (FuncResolve n []) #() = Eq (Val #(@functions _ (fnsP F n f') n [])) := by
      show (if n = n ∧ [] = ([] : List go.GoType) ∧ (#() : val) = #() then Eq (Val #f') else _) = _
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      show Eq (Val #f') = Eq (Val #(if n = n ∧ [] = ([] : List go.GoType) then f' else F.functions n []))
      rw [if_pos ⟨rfl, rfl⟩]
    refine @IsGoStepPureDet.mk _ (lctxP L n f') gctx _ _ _ (fun s s' e' => Iff.rfl) hp
  · have hf : @functions _ (fnsP F n0 f') n ts = @functions _ F n ts := tr_functions F n0 f' n ts hc
    have hp : ∀ v, @is_go_step_pure _ (lctxP L n0 f') (FuncResolve n ts) v = @is_go_step_pure _ L (FuncResolve n ts) v := by
      intro v
      show (if n = n0 ∧ ts = [] ∧ v = #() then Eq (Val #f') else _) = _
      rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
    have h1 := hcore n ts
    rw [hf]
    refine @IsGoStepPureDet.mk _ (lctxP L n0 f') gctx _ _ _ (fun s s' e' => ?_) ?_
    · show (@is_go_step_pure _ (lctxP L n0 f') (FuncResolve n ts) #() e' ∧ s = s') ↔ _
      rw [hp]
    · rw [hp]; exact h1.isGoStep_pure_det

/-- The names of the non-generic functions the semantics' `FuncUnfold` facts mention. -/
noncomputable def funcNamesNil : List GoString :=
  [github_com.goose_lang.primitive.RandomUint64, github_com.goose_lang.primitive.Assume,
   github_com.goose_lang.primitive.NewProph, github_com.mit_pdos.perennial.goose.model.channel.runtimePanic,
   github_com.mit_pdos.perennial.goose.model.strings.StringToByteSlice,
   github_com.mit_pdos.perennial.goose.model.strings.ByteSliceToString,
   github_com.mit_pdos.perennial.goose.model.strings.DecodeRune,
   github_com.mit_pdos.perennial.goose.model.strings.decoderune, go.panic]

theorem tr_C_ProphIdSemantics (h : @_root_.Perennial.go.ProphIdSemantics _ L F) :
    @_root_.Perennial.go.ProphIdSemantics _ (lctxP L n0 f') (fnsP F n0 f') := by
  cases h
  apply @_root_.Perennial.go.ProphIdSemantics.mk _ (lctxP L n0 f') (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›

theorem tr_C_CoreComparisonSemantics (h : @_root_.Perennial.go.CoreComparisonSemantics _ L gctx F) :
    @_root_.Perennial.go.CoreComparisonSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.CoreComparisonSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_›)

theorem tr_C_UntypedIntSemantics (h : @_root_.Perennial.go.UntypedIntSemantics _ L gctx F) :
    @_root_.Perennial.go.UntypedIntSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.UntypedIntSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_›)

theorem tr_C_IntSemantics (h : @_root_.Perennial.go.IntSemantics _ L gctx F) :
    @_root_.Perennial.go.IntSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.IntSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_›)

theorem tr_C_Int64Semantics (h : @_root_.Perennial.go.Int64Semantics _ L gctx F) :
    @_root_.Perennial.go.Int64Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Int64Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_›)

theorem tr_C_Int32Semantics (h : @_root_.Perennial.go.Int32Semantics _ L gctx F) :
    @_root_.Perennial.go.Int32Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Int32Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_›)

theorem tr_C_Int16Semantics (h : @_root_.Perennial.go.Int16Semantics _ L gctx F) :
    @_root_.Perennial.go.Int16Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Int16Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_›)

theorem tr_C_Int8Semantics (h : @_root_.Perennial.go.Int8Semantics _ L gctx F) :
    @_root_.Perennial.go.Int8Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Int8Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_›)

theorem tr_C_UintSemantics (h : @_root_.Perennial.go.UintSemantics _ L gctx F) :
    @_root_.Perennial.go.UintSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.UintSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_›)

theorem tr_C_Uint64Semantics (h : @_root_.Perennial.go.Uint64Semantics _ L gctx F) :
    @_root_.Perennial.go.Uint64Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Uint64Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_›)

theorem tr_C_Uint32Semantics (h : @_root_.Perennial.go.Uint32Semantics _ L gctx F) :
    @_root_.Perennial.go.Uint32Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Uint32Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_›)

theorem tr_C_Uint16Semantics (h : @_root_.Perennial.go.Uint16Semantics _ L gctx F) :
    @_root_.Perennial.go.Uint16Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Uint16Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_›)

theorem tr_C_Uint8Semantics (h : @_root_.Perennial.go.Uint8Semantics _ L gctx F) :
    @_root_.Perennial.go.Uint8Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Uint8Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_›)

theorem tr_C_UintptrSemantics (h : @_root_.Perennial.go.UintptrSemantics _ L gctx F) :
    @_root_.Perennial.go.UintptrSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.UintptrSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_›)

theorem tr_C_UntypedFloatSemantics (h : @_root_.Perennial.go.UntypedFloatSemantics _ L gctx F) :
    @_root_.Perennial.go.UntypedFloatSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.UntypedFloatSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_›)

theorem tr_C_Float64Semantics (h : @_root_.Perennial.go.Float64Semantics _ L gctx F) :
    @_root_.Perennial.go.Float64Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Float64Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_›)

theorem tr_C_Float32Semantics (h : @_root_.Perennial.go.Float32Semantics _ L gctx F) :
    @_root_.Perennial.go.Float32Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Float32Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_›)

theorem tr_C_Complex64Semantics (h : @_root_.Perennial.go.Complex64Semantics _ L gctx F) :
    @_root_.Perennial.go.Complex64Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Complex64Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_›)

theorem tr_C_Complex128Semantics (h : @_root_.Perennial.go.Complex128Semantics _ L gctx F) :
    @_root_.Perennial.go.Complex128Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.Complex128Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_›)

theorem tr_C_PredeclaredSemantics (hfresh : ∀ n : GoString, n = n0 → n ∈ funcNamesNil → False) (h : @_root_.Perennial.go.PredeclaredSemantics _ L gctx F) :
    @_root_.Perennial.go.PredeclaredSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.PredeclaredSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_›)

theorem tr_C_CoreSemantics (h : @_root_.Perennial.go.CoreSemantics _ L gctx F) :
    @_root_.Perennial.go.CoreSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  apply @_root_.Perennial.go.CoreSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›)

theorem tr_C_InterfaceSemantics (h : @_root_.Perennial.go.InterfaceSemantics _ L gctx F) :
    @_root_.Perennial.go.InterfaceSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.InterfaceSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_›)

theorem tr_C_ArraySemantics (h : @_root_.Perennial.go.ArraySemantics _ L gctx F) :
    @_root_.Perennial.go.ArraySemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.ArraySemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_›)

theorem tr_C_MapSemantics (h : @_root_.Perennial.go.MapSemantics _ L gctx F) :
    @_root_.Perennial.go.MapSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.MapSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_›)

theorem tr_C_SliceSemantics (h : @_root_.Perennial.go.SliceSemantics _ L gctx F) :
    @_root_.Perennial.go.SliceSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.SliceSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_›)

theorem tr_C_PlainSemantics (h : @_root_.Perennial.go.PlainSemantics _ L gctx F) :
    @_root_.Perennial.go.PlainSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.PlainSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_›)

theorem tr_C_unsafe_Semantics (h : @_root_.Perennial.«unsafe».Semantics _ L gctx F) :
    @_root_.Perennial.«unsafe».Semantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  apply @_root_.Perennial.«unsafe».Semantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_›)

theorem tr_C_PreSemantics (hfresh : ∀ n : GoString, n = n0 → n ∈ funcNamesNil → False) (h : @_root_.Perennial.go.PreSemantics _ L gctx F) :
    @_root_.Perennial.go.PreSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  try haveI := tr_C_unsafe_Semantics L F n0 f' ‹_›
  apply @_root_.Perennial.go.PreSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_› | exact tr_C_unsafe_Semantics L F n0 f' ‹_›)

theorem tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions (h : @_root_.Perennial.github_com.goose_lang.primitive.Mutex.TypeAssumptions _ gctx L F) :
    @_root_.Perennial.github_com.goose_lang.primitive.Mutex.TypeAssumptions _ gctx (lctxP L n0 f') (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  try haveI := tr_C_unsafe_Semantics L F n0 f' ‹_›
  try haveI := tr_C_PreSemantics L F n0 f' hfresh ‹_›
  apply @_root_.Perennial.github_com.goose_lang.primitive.Mutex.TypeAssumptions.mk _ gctx (lctxP L n0 f') (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_› | exact tr_C_unsafe_Semantics L F n0 f' ‹_› | exact tr_C_PreSemantics L F n0 f' hfresh ‹_›)

theorem tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions (h : @_root_.Perennial.github_com.goose_lang.primitive.ProphId.TypeAssumptions _ gctx L F) :
    @_root_.Perennial.github_com.goose_lang.primitive.ProphId.TypeAssumptions _ gctx (lctxP L n0 f') (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  try haveI := tr_C_unsafe_Semantics L F n0 f' ‹_›
  try haveI := tr_C_PreSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_›
  apply @_root_.Perennial.github_com.goose_lang.primitive.ProphId.TypeAssumptions.mk _ gctx (lctxP L n0 f') (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_› | exact tr_C_unsafe_Semantics L F n0 f' ‹_› | exact tr_C_PreSemantics L F n0 f' hfresh ‹_› | exact tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_›)

theorem tr_C_github_com_goose_lang_primitive_Assumptions (hfresh : ∀ n : GoString, n = n0 → n ∈ funcNamesNil → False) (h : @_root_.Perennial.github_com.goose_lang.primitive.Assumptions _ gctx L F) :
    @_root_.Perennial.github_com.goose_lang.primitive.Assumptions _ gctx (lctxP L n0 f') (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  try haveI := tr_C_unsafe_Semantics L F n0 f' ‹_›
  try haveI := tr_C_PreSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_›
  apply @_root_.Perennial.github_com.goose_lang.primitive.Assumptions.mk _ gctx (lctxP L n0 f') (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_› | exact tr_C_unsafe_Semantics L F n0 f' ‹_› | exact tr_C_PreSemantics L F n0 f' hfresh ‹_› | exact tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_›)

theorem tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions (h : @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.offerState.TypeAssumptions _ gctx L F) :
    @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.offerState.TypeAssumptions _ gctx (lctxP L n0 f') (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  try haveI := tr_C_unsafe_Semantics L F n0 f' ‹_›
  try haveI := tr_C_PreSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_›
  apply @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.offerState.TypeAssumptions.mk _ gctx (lctxP L n0 f') (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_› | exact tr_C_unsafe_Semantics L F n0 f' ‹_› | exact tr_C_PreSemantics L F n0 f' hfresh ‹_› | exact tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_›)

theorem tr_C_github_com_mit_pdos_perennial_goose_model_channel_Channel_TypeAssumptions (h : @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.Channel.TypeAssumptions _ gctx L F) :
    @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.Channel.TypeAssumptions _ gctx (lctxP L n0 f') (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  try haveI := tr_C_unsafe_Semantics L F n0 f' ‹_›
  try haveI := tr_C_PreSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_›
  apply @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.Channel.TypeAssumptions.mk _ gctx (lctxP L n0 f') (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_› | exact tr_C_unsafe_Semantics L F n0 f' ‹_› | exact tr_C_PreSemantics L F n0 f' hfresh ‹_› | exact tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_›)

theorem tr_C_github_com_mit_pdos_perennial_goose_model_channel_SelectDir_TypeAssumptions (h : @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.SelectDir.TypeAssumptions _ gctx L F) :
    @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.SelectDir.TypeAssumptions _ gctx (lctxP L n0 f') (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  try haveI := tr_C_unsafe_Semantics L F n0 f' ‹_›
  try haveI := tr_C_PreSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_Channel_TypeAssumptions L F n0 f' ‹_›
  apply @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.SelectDir.TypeAssumptions.mk _ gctx (lctxP L n0 f') (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_› | exact tr_C_unsafe_Semantics L F n0 f' ‹_› | exact tr_C_PreSemantics L F n0 f' hfresh ‹_› | exact tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_Channel_TypeAssumptions L F n0 f' ‹_›)

theorem tr_C_github_com_mit_pdos_perennial_goose_model_channel_Assumptions (hfresh : ∀ n : GoString, n = n0 → n ∈ funcNamesNil → False) (h : @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.Assumptions _ gctx L F) :
    @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.Assumptions _ gctx (lctxP L n0 f') (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  try haveI := tr_C_unsafe_Semantics L F n0 f' ‹_›
  try haveI := tr_C_PreSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_Channel_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_SelectDir_TypeAssumptions L F n0 f' ‹_›
  apply @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.channel.Assumptions.mk _ gctx (lctxP L n0 f') (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_› | exact tr_C_unsafe_Semantics L F n0 f' ‹_› | exact tr_C_PreSemantics L F n0 f' hfresh ‹_› | exact tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_Channel_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_SelectDir_TypeAssumptions L F n0 f' ‹_›)

theorem tr_C_ChanSemantics (hfresh : ∀ n : GoString, n = n0 → n ∈ funcNamesNil → False) (h : @_root_.Perennial.go.ChanSemantics _ L gctx F) :
    @_root_.Perennial.go.ChanSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  try haveI := tr_C_unsafe_Semantics L F n0 f' ‹_›
  try haveI := tr_C_PreSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_Channel_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_SelectDir_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_Assumptions L F n0 f' hfresh ‹_›
  apply @_root_.Perennial.go.ChanSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_› | exact tr_C_unsafe_Semantics L F n0 f' ‹_› | exact tr_C_PreSemantics L F n0 f' hfresh ‹_› | exact tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_Channel_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_SelectDir_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_Assumptions L F n0 f' hfresh ‹_›)

theorem tr_C_github_com_mit_pdos_perennial_goose_model_strings_Assumptions (hfresh : ∀ n : GoString, n = n0 → n ∈ funcNamesNil → False) (h : @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.Assumptions _ gctx L F) :
    @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.Assumptions _ gctx (lctxP L n0 f') (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  try haveI := tr_C_unsafe_Semantics L F n0 f' ‹_›
  try haveI := tr_C_PreSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_Channel_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_SelectDir_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_Assumptions L F n0 f' hfresh ‹_›
  try haveI := tr_C_ChanSemantics L F n0 f' hfresh ‹_›
  apply @_root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.Assumptions.mk _ gctx (lctxP L n0 f') (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_› | exact tr_C_unsafe_Semantics L F n0 f' ‹_› | exact tr_C_PreSemantics L F n0 f' hfresh ‹_› | exact tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_Channel_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_SelectDir_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_Assumptions L F n0 f' hfresh ‹_› | exact tr_C_ChanSemantics L F n0 f' hfresh ‹_›)

theorem tr_C_StringSemantics (hfresh : ∀ n : GoString, n = n0 → n ∈ funcNamesNil → False) (h : @_root_.Perennial.go.StringSemantics _ L gctx F) :
    @_root_.Perennial.go.StringSemantics _ (lctxP L n0 f') gctx (fnsP F n0 f') := by
  cases h
  try haveI := tr_C_ProphIdSemantics L F n0 f' ‹_›
  try haveI := tr_C_CoreComparisonSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedIntSemantics L F n0 f' ‹_›
  try haveI := tr_C_IntSemantics L F n0 f' ‹_›
  try haveI := tr_C_Int64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Int8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintSemantics L F n0 f' ‹_›
  try haveI := tr_C_Uint64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint16Semantics L F n0 f' ‹_›
  try haveI := tr_C_Uint8Semantics L F n0 f' ‹_›
  try haveI := tr_C_UintptrSemantics L F n0 f' ‹_›
  try haveI := tr_C_UntypedFloatSemantics L F n0 f' ‹_›
  try haveI := tr_C_Float64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Float32Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex64Semantics L F n0 f' ‹_›
  try haveI := tr_C_Complex128Semantics L F n0 f' ‹_›
  try haveI := tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_CoreSemantics L F n0 f' ‹_›
  try haveI := tr_C_InterfaceSemantics L F n0 f' ‹_›
  try haveI := tr_C_ArraySemantics L F n0 f' ‹_›
  try haveI := tr_C_MapSemantics L F n0 f' ‹_›
  try haveI := tr_C_SliceSemantics L F n0 f' ‹_›
  try haveI := tr_C_PlainSemantics L F n0 f' ‹_›
  try haveI := tr_C_unsafe_Semantics L F n0 f' ‹_›
  try haveI := tr_C_PreSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_Channel_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_SelectDir_TypeAssumptions L F n0 f' ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_channel_Assumptions L F n0 f' hfresh ‹_›
  try haveI := tr_C_ChanSemantics L F n0 f' hfresh ‹_›
  try haveI := tr_C_github_com_mit_pdos_perennial_goose_model_strings_Assumptions L F n0 f' hfresh ‹_›
  apply @_root_.Perennial.go.StringSemantics.mk _ (lctxP L n0 f') gctx (fnsP F n0 f')
  all_goals first
    | assumption
    | (tr_simp; assumption)
    | (rw [tr_FuncUnfold F n0 f' _ _ _ (by simp only [and_true]; intro h; exact hfresh _ h (by simp [funcNamesNil]))]; assumption)
    | exact tr_resolve L F n0 f' ‹_›
    | (simp only [tr_IsUnderlying, tr_tagged', tr_det', trc_tag_Convert, tr_functions F n0 f' github_com.mit_pdos.perennial.goose.model.strings.StringToByteSlice [] (fun h => hfresh _ h.1 (by simp [funcNamesNil])), tr_functions F n0 f' github_com.mit_pdos.perennial.goose.model.strings.ByteSliceToString [] (fun h => hfresh _ h.1 (by simp [funcNamesNil]))]; assumption)
    | (first | exact tr_C_ProphIdSemantics L F n0 f' ‹_› | exact tr_C_CoreComparisonSemantics L F n0 f' ‹_› | exact tr_C_UntypedIntSemantics L F n0 f' ‹_› | exact tr_C_IntSemantics L F n0 f' ‹_› | exact tr_C_Int64Semantics L F n0 f' ‹_› | exact tr_C_Int32Semantics L F n0 f' ‹_› | exact tr_C_Int16Semantics L F n0 f' ‹_› | exact tr_C_Int8Semantics L F n0 f' ‹_› | exact tr_C_UintSemantics L F n0 f' ‹_› | exact tr_C_Uint64Semantics L F n0 f' ‹_› | exact tr_C_Uint32Semantics L F n0 f' ‹_› | exact tr_C_Uint16Semantics L F n0 f' ‹_› | exact tr_C_Uint8Semantics L F n0 f' ‹_› | exact tr_C_UintptrSemantics L F n0 f' ‹_› | exact tr_C_UntypedFloatSemantics L F n0 f' ‹_› | exact tr_C_Float64Semantics L F n0 f' ‹_› | exact tr_C_Float32Semantics L F n0 f' ‹_› | exact tr_C_Complex64Semantics L F n0 f' ‹_› | exact tr_C_Complex128Semantics L F n0 f' ‹_› | exact tr_C_PredeclaredSemantics L F n0 f' hfresh ‹_› | exact tr_C_CoreSemantics L F n0 f' ‹_› | exact tr_C_InterfaceSemantics L F n0 f' ‹_› | exact tr_C_ArraySemantics L F n0 f' ‹_› | exact tr_C_MapSemantics L F n0 f' ‹_› | exact tr_C_SliceSemantics L F n0 f' ‹_› | exact tr_C_PlainSemantics L F n0 f' ‹_› | exact tr_C_unsafe_Semantics L F n0 f' ‹_› | exact tr_C_PreSemantics L F n0 f' hfresh ‹_› | exact tr_C_github_com_goose_lang_primitive_Mutex_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_ProphId_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_goose_lang_primitive_Assumptions L F n0 f' hfresh ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_offerState_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_Channel_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_SelectDir_TypeAssumptions L F n0 f' ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_channel_Assumptions L F n0 f' hfresh ‹_› | exact tr_C_ChanSemantics L F n0 f' hfresh ‹_› | exact tr_C_github_com_mit_pdos_perennial_goose_model_strings_Assumptions L F n0 f' hfresh ‹_›)

end

section fsbundle
open Iris Iris.BI Iris.ProgramLogic Iris.Std
/-! A concrete extension bundle and its ghost-state functors, copied from Perennial's
`GooseLang/Ext/Fs/Adequacy.lean` (not built in this checkout): plain definitions, no axioms. -/
@[reducible] def fsExts : GooseExts := ⟨[fsExt]⟩
attribute [local instance] fsExts
@[reducible] def fsExtsSemantics : GooseSemantics := ⟨(fs_semantics, ⟨⟩)⟩
@[reducible] noncomputable def fsExtsInterp : GooseInterp := ⟨(fs_interp, ⟨⟩)⟩
attribute [local instance] fsExtsSemantics fsExtsInterp
noncomputable def fsGF : BundledGFunctors := fun
  | 0 => ⟨AllURF⟩
  | 1 => ⟨InvMapF⟩
  | 2 => ⟨constOF CoPsetDisjL⟩
  | 3 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 4 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 5 => ⟨constOF (NaHeapUR Loc val)⟩
  | 6 => ⟨constOF (HeapView proph_id (Agree (DiscreteO (List val))) (GMap proph_id))⟩
  | 7 => ⟨constOF (HeapView GoString (Agree (DiscreteO (List w8))) (GMap GoString))⟩
  | 8 => ⟨constOF (HeapView GoString (Agree (DiscreteO GName)) (GMap GoString))⟩
  | 9 => ⟨constOF MetaUR⟩
  | 10 => ⟨GhostVarF (GMap GoString Bool)⟩
  | _ => ⟨constOF Unit⟩
noncomputable instance fsGpreS : GooseGpreS fsGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (⟨⟨⟨7, rfl⟩⟩, ⟨⟨8, rfl⟩⟩, ⟨9, rfl⟩⟩, PUnit.unit)
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨10, rfl⟩⟩
  goosePreGAllG := allGOfSlot 0 rfl
end fsbundle

section main
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Language.Notation EctxLanguage.Notation

/-- The function the perturbed table gives `runtime.init.0`: it returns `true`, not `()`. -/
noncomputable def badF [GooseExts] : GoFunc := ⟨BAnon, BAnon, Val (LitV (LitBool true))⟩

theorem sem_fn_cast [GooseExts] [gctx : GoGlobalContext] {L1 L2 : GoLocalContext} (h : L1 = L2)
    (S : @go.Semantics _ L1 gctx) :
    (@Eq.rec GoLocalContext L1 (fun L _ => @go.Semantics _ L gctx) S L2 h).sem_fn = S.sem_fn := by
  subst h; rfl

theorem hfresh0 [GooseExts] [gctx : GoGlobalContext] :
    ∀ n : GoString, n = runtime.init.«0» → n ∈ funcNamesNil → False := by
  intro n hn hm; subst hn; revert hm
  simp only [funcNamesNil, runtime.init.«0», github_com.goose_lang.primitive.RandomUint64,
    github_com.goose_lang.primitive.Assume, github_com.goose_lang.primitive.NewProph,
    github_com.mit_pdos.perennial.goose.model.channel.runtimePanic,
    github_com.mit_pdos.perennial.goose.model.strings.StringToByteSlice,
    github_com.mit_pdos.perennial.goose.model.strings.ByteSliceToString,
    github_com.mit_pdos.perennial.goose.model.strings.DecodeRune,
    github_com.mit_pdos.perennial.goose.model.strings.decoderune, go.panic]
  decide

/-- The perturbed semantics: `S` with `runtime.init.0` mapped to `badF`. -/
noncomputable def semP [GooseExts] [gctx : GoGlobalContext] (L : GoLocalContext) (S : @go.Semantics _ L gctx) :
    @go.Semantics _ (lctxP L runtime.init.«0» badF) gctx :=
  @go.Semantics.mk _ (lctxP L runtime.init.«0» badF) gctx (fnsP S.sem_fn runtime.init.«0» badF)
    (tr_C_PreSemantics L S.sem_fn _ badF hfresh0 S.core_sem)
    (tr_C_ChanSemantics L S.sem_fn _ badF hfresh0 S.chan_sem)
    (tr_C_StringSemantics L S.sem_fn _ badF hfresh0 S.string_sem)

/-- **No `go.Semantics` exists** (given `runtime.initFuncsOk`), for any extension bundle that has a
ghost-state precondition `GooseGpreS` and initial extension states its interpretations accept. -/
theorem no_go_semantics_of [GooseExts] [GooseSemantics] [GooseInterp] {GF : BundledGFunctors}
    [hPre : GooseGpreS GF] (w : ExtsLocalState exts) (gw : ExtsGlobalState exts)
    (Hinitg : extsInitgP gw) (Hinit : extsInitP w gw)
    [gctx : GoGlobalContext] (n0 : GoString) (hfresh : ∀ n : GoString, n = n0 → n ∈ funcNamesNil → False)
    (Hax : ∀ [hG : HeapGS .hasLC GF] [sem : @go.Semantics _ hG.goose_localGS.goose_go_local_context gctx],
      {{ (True : IProp GF) }} (App (Val (@! n0)) (Val #())) {{ RET #(); True }})
    (L : GoLocalContext) (S : @go.Semantics _ L gctx) : False := by
  let semP : @go.Semantics _ (lctxP L n0 badF) gctx :=
    @go.Semantics.mk _ (lctxP L n0 badF) gctx (fnsP S.sem_fn n0 badF)
      (tr_C_PreSemantics L S.sem_fn _ badF hfresh S.core_sem)
      (tr_C_ChanSemantics L S.sem_fn _ badF hfresh S.chan_sem)
      (tr_C_StringSemantics L S.sem_fn _ badF hfresh S.string_sem)
  have hunit : (#() : val) = LitV LitUnit := by
    haveI := S
    exact congrFun (go.intoVal_unfold Unit) ()
  have hfunc : (#(badF : GoFunc) : val) = RecV BAnon BAnon (Val (LitV (LitBool true))) := by
    haveI := S
    exact congrFun (go.intoVal_unfold GoFunc) badF
  let σ : state := { heap := ∅, goState := ⟨lctxP L n0 badF, ∅⟩, world := w, threads := 1 }
  let g : GlobalState := { globalWorld := gw, usedProphId := ∅ }
  let e : Expr := App (Val #(badF : GoFunc)) (Val #())
  let wv : val := LitV (LitBool true)
  have he : e = App (Val (RecV BAnon BAnon (Val wv))) (Val (LitV LitUnit)) := by
    simp only [e, wv, hfunc, hunit]
  have Hwp : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = 2 →
      threadBound GF = 3 →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      ⊢ extsGlobalStart (GF := GF) g.globalWorld -∗
        extsLocalStart (GF := GF) σ.world -∗
        ownGoState σ.goState.packageState -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
    intro hG _ _ hl
    let Sh : @go.Semantics _ hG.goose_localGS.goose_go_local_context gctx :=
      @Eq.rec GoLocalContext _ (fun L _ => @go.Semantics _ L gctx) semP _ hl.symm
    have hfn : @functions _ Sh.sem_fn n0 [] = badF := by
      have h1 : Sh.sem_fn = fnsP S.sem_fn n0 badF := (sem_fn_cast hl.symm semP).trans rfl
      rw [h1]
      show (if n0 = n0 ∧ ([] : List go.GoType) = [] then badF else _) = badF
      rw [if_pos ⟨rfl, rfl⟩]
    have key := @Hax hG Sh
    rw [hfn] at key
    iintro _ _ _ _
    imodintro
    iapply key
    · itrivial
    · inext
      iintro _
      ipureintro
      rfl
  have hb : HeadStep e (σ, g) [] (Val wv) (σ, g) [] := by
    rw [he]
    refine HeadStep.base ?_ (BaseStep.BetaS BAnon BAnon (Val wv) (LitV LitUnit) (σ, g))
    rintro p ⟨Ki, _, hK⟩
    cases Ki <;> simp [fillItem] at hK
  have Hsteps : RealNsteps 1 ([e], (σ, g)) [] ([Val wv], (σ, g)) := by
    have hp : @PrimStep.primStep _ _ _ gooseRealLang.toPrimStep (e, (σ, g)) [] (Val wv, (σ, g), []) :=
      @EctxLanguage.primStep_of_baseStep _ _ _ _ _
        (@EctxItemLanguage.instEctxLanguage _ _ _ _ _ gooseRealEctxiLang) _ _ _ _ _ _ hb
    have hs := @Language.Step.of_primStep _ _ _ _ gooseRealLang e (σ, g) [] (Val wv) (σ, g) [] hp [] []
    exact @Language.NSteps.cons _ _ _ _ gooseRealLang 0 _ _ _ [] [] hs (@Language.NSteps.refl _ _ _ _ gooseRealLang _)
  have Hlive : RealThreadsBelow 3 1 ([e], ((σ, g) : CfgState)) := by
    intro k κs ρ' hk hst
    have := real_nsteps_threads hst
    simp only at this ⊢
    have h1 : σ.threads = 1 := rfl
    omega
  have H := goose_adequacy (GF := GF) 2 3 e σ g (fun v => v = #())
    (fun p h => intoVal_ne_PanicV () p h.symm) Hinitg Hinit Hwp
    1 [] [Val wv] (σ, g) Hsteps (by omega) rfl Hlive
  have hw := H.1 wv [] rfl
  rw [hunit] at hw
  revert hw
  simp [wv]

section fs
attribute [local instance] fsExts fsExtsSemantics fsExtsInterp
/-- Closed, over the bundle `[fsExt]`: no `go.Semantics` instance, for any Go context. -/
theorem no_go_semantics_closed :
    ∀ [gctx : GoGlobalContext] (L : GoLocalContext), @go.Semantics fsExts L gctx → False :=
  fun L S => no_go_semantics_of (GF := fsGF) default default ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ runtime.init.«0» hfresh0
    (fun {hG} {sem} => runtime.initFuncsOk (hG := hG) (sem := sem) _ List.mem_cons_self) L S
end fs

end main


section k8s
open Perennial.EtcdGrove
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp

theorem att_rootForm : Fs.RootForm (slashB :: [97]) :=
  Fs.att_rootForm_one [97] (by decide)

/-- **Over the k8s top-level statement's bundle `etcdNetExts`: no `go.Semantics`**, for any Go context. -/
theorem no_go_semantics_etcdNet :
    ∀ [gctx : GoGlobalContext] (L : GoLocalContext), @go.Semantics etcdNetExts L gctx → False := by
  intro gctx L S
  let w : ExtsLocalState etcdNetExts.exts := (default, (Fs.att_fsOneRoot (slashB :: [97]), default))
  let gw : ExtsGlobalState etcdNetExts.exts := default
  have Hinitg : extsInitgP gw := ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩
  have Hinit : extsInitP w gw :=
    ⟨trivial, Fs.att_fsInit_att_fsOneRoot _ att_rootForm, trivial, trivial, trivial, trivial⟩
  exact no_go_semantics_of (GF := etcd_dist.etcdDistGF) (hPre := @etcd_dist.etcdDistGF_gooseGpreS clock_semantics)
    w gw Hinitg Hinit runtime.init.«0» hfresh0
    (fun {hG} {sem} => runtime.initFuncsOk (hG := hG) (sem := sem) _ List.mem_cons_self) L S

/-- **The k8s top-level statement, from `runtime.initFuncsOk` alone**: its premises include a
`go.Semantics` instance over `etcdNetExts`, which `no_go_semantics_etcdNet` refutes. -/
theorem k8s_spec_vacuous : Perennial.EtcdGrove.k8s_dist.k8s_robust_nocrash.spec := by
  unfold Perennial.EtcdGrove.k8s_dist.k8s_robust_nocrash.spec
  intro gctx lctx sem
  exact (no_go_semantics_etcdNet lctx sem).elim

end k8s


section k8s_more
open Perennial.EtcdGrove
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp

theorem etcdNet_init : ∃ (w : ExtsLocalState etcdNetExts.exts) (gw : ExtsGlobalState etcdNetExts.exts),
    extsInitgP gw ∧ extsInitP w gw :=
  ⟨(default, (Fs.att_fsOneRoot (slashB :: [97]), default)), default,
    ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩,
    ⟨trivial, Fs.att_fsInit_att_fsOneRoot _ att_rootForm, trivial, trivial, trivial, trivial⟩⟩

theorem no_go_semantics_net_http :
    ∀ [gctx : GoGlobalContext] (L : GoLocalContext), @go.Semantics etcdNetExts L gctx → False := by
  intro gctx L S
  obtain ⟨w, gw, h1, h2⟩ := etcdNet_init
  exact no_go_semantics_of (GF := etcd_dist.etcdDistGF) (hPre := @etcd_dist.etcdDistGF_gooseGpreS clock_semantics)
    w gw h1 h2 net.http.init.«0» (by intro m hm hmem; subst hm; revert hmem; simp only [funcNamesNil, github_com.goose_lang.primitive.RandomUint64,
    github_com.goose_lang.primitive.Assume, github_com.goose_lang.primitive.NewProph,
    github_com.mit_pdos.perennial.goose.model.channel.runtimePanic,
    github_com.mit_pdos.perennial.goose.model.strings.StringToByteSlice,
    github_com.mit_pdos.perennial.goose.model.strings.ByteSliceToString,
    github_com.mit_pdos.perennial.goose.model.strings.DecodeRune,
    github_com.mit_pdos.perennial.goose.model.strings.decoderune, go.panic, net.http.init.«0»]; decide)
    (fun {hG} {sem} => net.http.initFuncsOk (hG := hG) (sem := sem) _ List.mem_cons_self) L S

theorem no_go_semantics_etcdserver :
    ∀ [gctx : GoGlobalContext] (L : GoLocalContext), @go.Semantics etcdNetExts L gctx → False := by
  intro gctx L S
  obtain ⟨w, gw, h1, h2⟩ := etcdNet_init
  exact no_go_semantics_of (GF := etcd_dist.etcdDistGF) (hPre := @etcd_dist.etcdDistGF_gooseGpreS clock_semantics)
    w gw h1 h2 go_etcd_io.etcd.server.v3.etcdserver.init.«0» (by intro m hm hmem; subst hm; revert hmem; simp only [funcNamesNil, github_com.goose_lang.primitive.RandomUint64,
    github_com.goose_lang.primitive.Assume, github_com.goose_lang.primitive.NewProph,
    github_com.mit_pdos.perennial.goose.model.channel.runtimePanic,
    github_com.mit_pdos.perennial.goose.model.strings.StringToByteSlice,
    github_com.mit_pdos.perennial.goose.model.strings.ByteSliceToString,
    github_com.mit_pdos.perennial.goose.model.strings.DecodeRune,
    github_com.mit_pdos.perennial.goose.model.strings.decoderune, go.panic, go_etcd_io.etcd.server.v3.etcdserver.init.«0»]; decide)
    (fun {hG} {sem} => go_etcd_io.etcd.server.v3.etcdserver.initFuncsOk (hG := hG) (sem := sem) _ List.mem_cons_self) L S

theorem no_go_semantics_clientv3 :
    ∀ [gctx : GoGlobalContext] (L : GoLocalContext), @go.Semantics etcdNetExts L gctx → False := by
  intro gctx L S
  obtain ⟨w, gw, h1, h2⟩ := etcdNet_init
  exact no_go_semantics_of (GF := etcd_dist.etcdDistGF) (hPre := @etcd_dist.etcdDistGF_gooseGpreS clock_semantics)
    w gw h1 h2 go_etcd_io.etcd.client.v3.init.«0» (by intro m hm hmem; subst hm; revert hmem; simp only [funcNamesNil, github_com.goose_lang.primitive.RandomUint64,
    github_com.goose_lang.primitive.Assume, github_com.goose_lang.primitive.NewProph,
    github_com.mit_pdos.perennial.goose.model.channel.runtimePanic,
    github_com.mit_pdos.perennial.goose.model.strings.StringToByteSlice,
    github_com.mit_pdos.perennial.goose.model.strings.ByteSliceToString,
    github_com.mit_pdos.perennial.goose.model.strings.DecodeRune,
    github_com.mit_pdos.perennial.goose.model.strings.decoderune, go.panic, go_etcd_io.etcd.client.v3.init.«0»]; decide)
    (fun {hG} {sem} => go_etcd_io.etcd.client.v3.initFuncsOk (hG := hG) (sem := sem) _ List.mem_cons_self) L S

theorem no_go_semantics_metav1 :
    ∀ [gctx : GoGlobalContext] (L : GoLocalContext), @go.Semantics etcdNetExts L gctx → False := by
  intro gctx L S
  obtain ⟨w, gw, h1, h2⟩ := etcdNet_init
  exact no_go_semantics_of (GF := etcd_dist.etcdDistGF) (hPre := @etcd_dist.etcdDistGF_gooseGpreS clock_semantics)
    w gw h1 h2 k8s_io.apimachinery.pkg.apis.meta.v1.init.«0» (by intro m hm hmem; subst hm; revert hmem; simp only [funcNamesNil, github_com.goose_lang.primitive.RandomUint64,
    github_com.goose_lang.primitive.Assume, github_com.goose_lang.primitive.NewProph,
    github_com.mit_pdos.perennial.goose.model.channel.runtimePanic,
    github_com.mit_pdos.perennial.goose.model.strings.StringToByteSlice,
    github_com.mit_pdos.perennial.goose.model.strings.ByteSliceToString,
    github_com.mit_pdos.perennial.goose.model.strings.DecodeRune,
    github_com.mit_pdos.perennial.goose.model.strings.decoderune, go.panic, k8s_io.apimachinery.pkg.apis.meta.v1.init.«0»]; decide)
    (fun {hG} {sem} => k8s_io.apimachinery.pkg.apis.meta.v1.initFuncsOk (hG := hG) (sem := sem) _ List.mem_cons_self) L S

theorem no_go_semantics_grpclog :
    ∀ [gctx : GoGlobalContext] (L : GoLocalContext), @go.Semantics etcdNetExts L gctx → False := by
  intro gctx L S
  obtain ⟨w, gw, h1, h2⟩ := etcdNet_init
  exact no_go_semantics_of (GF := etcd_dist.etcdDistGF) (hPre := @etcd_dist.etcdDistGF_gooseGpreS clock_semantics)
    w gw h1 h2 google_golang_org.grpc.grpclog.init.«0» (by intro m hm hmem; subst hm; revert hmem; simp only [funcNamesNil, github_com.goose_lang.primitive.RandomUint64,
    github_com.goose_lang.primitive.Assume, github_com.goose_lang.primitive.NewProph,
    github_com.mit_pdos.perennial.goose.model.channel.runtimePanic,
    github_com.mit_pdos.perennial.goose.model.strings.StringToByteSlice,
    github_com.mit_pdos.perennial.goose.model.strings.ByteSliceToString,
    github_com.mit_pdos.perennial.goose.model.strings.DecodeRune,
    github_com.mit_pdos.perennial.goose.model.strings.decoderune, go.panic, google_golang_org.grpc.grpclog.init.«0»]; decide)
    (fun {hG} {sem} => google_golang_org.grpc.grpclog.initFuncsOk (hG := hG) (sem := sem) _ List.mem_cons_self) L S

/--
info: 'Perennial.Attack.no_go_semantics_grpclog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 google_golang_org.grpc.grpclog.initFuncsOk]
-/
#guard_msgs in
#print axioms no_go_semantics_grpclog

end k8s_more

end Perennial.Attack

#print axioms Perennial.Attack.no_go_semantics_closed
#check @Perennial.Attack.no_go_semantics_closed
#print axioms Perennial.Attack.no_go_semantics_etcdNet
#print axioms Perennial.Attack.k8s_spec_vacuous
#print axioms Perennial.Attack.no_go_semantics_net_http
#print axioms Perennial.Attack.no_go_semantics_etcdserver
#print axioms Perennial.Attack.no_go_semantics_clientv3
#print axioms Perennial.Attack.no_go_semantics_metav1
#print axioms Perennial.Attack.no_go_semantics_grpclog

theorem Perennial.Attack.etcd_spec_vacuous : Perennial.EtcdGrove.etcd_dist.etcd_robust_nocrash.spec := by
  unfold Perennial.EtcdGrove.etcd_dist.etcd_robust_nocrash.spec
  intro gctx lctx sem
  exact (Perennial.Attack.no_go_semantics_etcdNet lctx sem).elim

#print axioms Perennial.Attack.etcd_spec_vacuous
