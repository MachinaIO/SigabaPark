import Definitions.Def_Foundations_SigmaVectorContinuation
import Definitions.Def_Foundations_ConversationHybridError
import CslibFrontier.Probability.Forking

/-! # Public-state multi-session rewind on a clocked tape

The first pass and replay share the same supplied adversary machine and
private state. A deterministic component selects the common-prefix splice.
Both challenge vectors come from one vector sampler. -/
namespace Foundations.ConversationForkTape
open SigabaNeo Cslib Probability Probability.PMF LinearSigma.Generic Turing.MultiTapeTM
variable {q r : ℕ} [NeZero q] {C S B Y : Type} [Fintype C] [Nonempty C] [DecidableEq C]
abbrev Vec (r : ℕ) (C : Type) := Fin r → C
abbrev Result (r : ℕ) (B : Type) := Option (Fin r) × B

def replay (x : Result r B) (h h' : Vec r C) : Vec r C :=
  x.1.elim h' (fun j => Forking.splice j h h')

def select (x y : Result r B) (h h' : Vec r C) : Option (Fin r × B × B) :=
  match x.1 with
  | none => none
  | some j => if y.1=some j ∧ h j ≠ h' j then some (j,x.2,y.2) else none

def vectors (e : ZMod q ≃ C) : (Fin (r+r) → ZMod q) ≃ (Vec r C × Vec r C) :=
  (Equiv.piCongrRight (fun _ => e)).trans (Fin.appendEquiv r r).symm

theorem ideal (e : ZMod q ≃ C) (s : S) (A : S → Vec r C → Result r B)
    (out : Option (Fin r × B × B) → Y) :
    (uniformOfFintype (Fin (r+r) → ZMod q)).map (fun w =>
      let v := vectors e w
      let x := A s v.1
      out (select x (A s (replay x v.1 v.2)) v.1 v.2)) =
    (Forking.fork (PMF.pure s) A).map out := by
  let f := fun v : Vec r C × Vec r C =>
    let x := A s v.1
    out (select x (A s (replay x v.1 v.2)) v.1 v.2)
  change (uniformOfFintype _).map (f ∘ vectors e) = _
  rw [←PMF.map_comp,uniformOfFintype_map_equiv,←uniformOfFintype_prod]
  simp only [Forking.fork,PMF.map_bind,PMF.map_comp,PMF.pure_bind,PMF.pure_map,
    Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure]
  congr 1; funext h
  rw [←PMF.bind_pure_comp]
  congr 1; funext j
  cases hx : (A s h).1 <;> simp [f,select,replay,hx,Function.comp_def]

structure Ports (r t : ℕ) (e : ZMod q ≃ C) (A : S → Vec r C → Result r B)
    (out : Option (Fin r × B × B) → Y) where
  state : S → Word
  vec : Vec r C → Word
  result : Result r B → Word
  read : Word → Y
  cap : ℕ
  prepare : Machine
  adv : Machine
  splice : Machine
  finish : Machine
  start_fit : ∀ s,(frame []++state s).length ≤ cap
  arg_fit : ∀ s h h', (encodeTuple [encodeTuple [state s,vec h],state s,vec h,vec h']).length ≤ cap
  replay_fit : ∀ s h h' x, (encodeTuple [encodeTuple [state s,vec (replay x h h')],result x,vec h,vec h']).length ≤ cap
  prepare_law : ∀ s (w : Word), w.length=t*(r+r) →
    let v := vectors e (LinearSigma.unpack q t (r+r) w)
    prepare.run (frame w++state s) = PMF.pure (encodeTuple [encodeTuple [state s,vec v.1],state s,vec v.1,vec v.2])
  adv_law : ∀ s h, adv.run (encodeTuple [state s,vec h]) = PMF.pure (result (A s h))
  splice_law : ∀ s h h' x, splice.run (encodeTuple [result x,state s,vec h,vec h']) =
    PMF.pure (encodeTuple [encodeTuple [state s,vec (replay x h h')],result x,vec h,vec h'])
  finish_law : ∀ h h' x y, (finish.run (encodeTuple [result y,result x,vec h,vec h'])).map read =
    PMF.pure (out (select x y h h'))

variable {e : ZMod q ≃ C} {t : ℕ} {A : S → Vec r C → Result r B} {out : Option (Fin r × B × B) → Y}
variable (P : Ports r t e A out)
noncomputable def body := P.prepare.andThenLin ((Carry.onFirst P.adv P.cap).andThenLin
  (P.splice.andThenLin ((Carry.onFirst P.adv P.cap).andThenLin P.finish)))
noncomputable def machine := SigmaVectorContinuation.machine (r+r) t P.cap (body P)

private theorem pass (arg : Word) (rest : List Word) (ans : Word)
    (fit : (encodeTuple (arg::rest)).length ≤ P.cap) (law : P.adv.run arg=PMF.pure ans) :
    (Carry.onFirst P.adv P.cap).run (encodeTuple (arg::rest))=PMF.pure (encodeTuple (ans::rest)) := by
  simp only [SigabaNeo.Tape.Prog.encodeTuple_cons] at fit ⊢
  rw [Carry.run_onFirst _ _ _ _ fit,law,PMF.pure_map]

theorem approximation [Fintype Y] (s : S) :
    dist (((machine P).run (frame []++P.state s)).map P.read)
      ((Forking.fork (PMF.pure s) A).map out) ≤ (r+r:ℕ)*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by
  rw [←ideal e]
  apply SigmaVectorContinuation.approximation (next:=fun w =>
    let v := vectors e w
    let x := A s v.1
    PMF.pure (out (select x (A s (replay x v.1 v.2)) v.1 v.2))) _ _ _ _ _ (P.start_fit s)
  intro w hw
  let v := vectors e (LinearSigma.unpack q t (r+r) w)
  let x := A s v.1
  rw [body,Machine.run_andThenLin,P.prepare_law _ _ hw,PMF.pure_bind,Machine.run_andThenLin,
    pass P _ _ _ (P.arg_fit s v.1 v.2) (P.adv_law s v.1),PMF.pure_bind,Machine.run_andThenLin,
    P.splice_law,PMF.pure_bind,Machine.run_andThenLin,pass P _ _ _ (P.replay_fit s v.1 v.2 x)
      (P.adv_law s _),PMF.pure_bind,P.finish_law]

end Foundations.ConversationForkTape
