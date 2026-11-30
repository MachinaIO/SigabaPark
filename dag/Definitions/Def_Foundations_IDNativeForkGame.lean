import Definitions.Def_Foundations_IDNativeReplay
/-! # The named-session success probability of a native verifier game
The challenger runs the attacker through its ordinary stateful oracle interface.
The guess and its response are parsed after the machine clock expires. -/
namespace Foundations.IDNativeForkGame
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork IDNativeReplay
open Classical in
noncomputable def judge {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (y : R.Y)
    (v : Fin r → C p.chalLen) (a : W × List W) : Option (Fin r) × Pass R.Y :=
  match IDRepeatedHost.readSlot (r:=r) a.1 with
  | none => (none,⟨y,[],[],[]⟩)
  | some (j,z) =>
    let t := a.2[j.val]?.getD []
    let c := List.ofFn (v j)
    (if j.val<a.2.length ∧ Accepting p J y t c z then some j else none,⟨y,t,c,z⟩)
noncomputable def game (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (A : Machine 1)
    (views : PMF (R.Y × W)) : PMF Bool :=
  views.bind fun k => (PMF.uniformOfFintype (Fin r → C p.chalLen)).bind fun v =>
    (A.runWith bank k.2 (List.ofFn v,[])).map (fun a => (judge R p J k.1 v (a.1,a.2.2)).1.isSome)
theorem coupled (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (A : Machine 1)
    (views : PMF (R.Y × W)) :
    game r R p J A views=Forking.accept (seeds A views) (pass (r:=r) R p J A) := by
  unfold game
  change _=(views.bind (fun k => (uniformWord A.time).map (fun b => (k.1,k.2,b)))).bind
    (fun s => (PMF.uniformOfFintype (Fin r → C p.chalLen)).bind
      (fun v => PMF.pure ((pass R p J A s v).1.isSome)))
  simp only [PMF.bind_bind,PMF.bind_map]
  apply congrArg (PMF.bind views)
  funext k
  change _=(uniformWord A.time).bind (fun b => (PMF.uniformOfFintype (Fin r → C p.chalLen)).bind (fun v => PMF.pure ((pass R p J A (k.1,k.2,b) v).1.isSome)))
  rw [PMF.bind_comm (uniformWord A.time) _ (fun b v => PMF.pure ((pass R p J A (k.1,k.2,b) v).1.isSome))]
  apply congrArg (PMF.bind (PMF.uniformOfFintype (Fin r → C p.chalLen)))
  funext v
  have eq := congrArg (PMF.map (fun a => (judge R p J k.1 v a).1.isSome)) (execution A k.2 v)
  change _=(uniformWord A.time).bind (PMF.pure ∘ fun b => (judge R p J k.1 v (evaluate A k.2 b v)).1.isSome)
  rw [PMF.bind_pure_comp]
  simpa only [PMF.map_comp,Function.comp_def,PMF.bind_pure_comp] using eq
theorem security {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (hs : SpecialSound R p J)
    (A : Machine 1) (views : PMF (R.Y × W)) :
    let ε := (game r R p J A views true).toReal
    ε^2/r-ε/2^p.chalLen≤((Forking.fork (seeds A views) (pass (r:=r) R p J A)).bind (extractPass R p J) true).toReal := by
  rw [coupled]
  exact IDNamedFork.security R p J hs A views
end Foundations.IDNativeForkGame
