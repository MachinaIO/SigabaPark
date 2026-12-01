import Definitions.Def_Foundations_IDHostWitness
import Definitions.Def_Foundations_IDForkDom
/-! # Tight named-verifier security for the randomized closed tape inverter -/
namespace Foundations.IDSampledSecurity
open SigabaNeo Cslib Probability IDNamedFork SigmaProtocol
open IDHostWitness (build)
open Classical in
noncomputable def invert (r L : ℕ) (R : Relation) (p : Params) (J : Impl sig) (A : Machine 1)
    (views : PMF (R.Y × W)) : PMF Bool :=
  views.bind fun s => ((IDHostRandom.machine (build A r p.chalLen L J)).run
    (encodeTuple [s.2,paramsWord R p,R.encY s.1])).map (fun w => decide (R.IsWitWord w s.1))
open Classical in
theorem security (r L : ℕ) (R : Relation) (p : Params) (J : Impl sig) (hs : SpecialSound R p J) (A : Machine 1)
    (views : PMF (R.Y × W)) (fits : ∀ s∈views.support,(encodeTuple [s.2,paramsWord R p,R.encY s.1]).length≤L) :
    let ε := (IDNativeForkGame.game r R p J A views true).toReal
    ε^2/r-ε/2^p.chalLen≤(invert r L R p J A views true).toReal := by
  apply (IDNativeForkGame.security (r:=r) R p J hs A views).trans
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  let i := build A r p.chalLen L J
  let finish := fun (k : R.Y × W) (b : W) (v u : Fin r → C p.chalLen) =>
    (i.E.run (IDHostRandom.payload i k.2 b (paramsWord R p) (R.encY k.1) v u)).map fun w => decide (R.IsWitWord w k.1)
  have law : invert r L R p J A views=views.bind fun k => (uniformWord A.time).bind fun b =>
      (PMF.uniformOfFintype (Fin r → C p.chalLen)).bind fun v => (PMF.uniformOfFintype (Fin r → C p.chalLen)).bind (finish k b v) := by
    unfold invert
    apply PMF.bind_congr_on_support
    intro k hk
    rw [IDHostRandom.execution i _ _ _ (fits k hk)]
    simp only [PMF.map_bind,finish];rfl
  rw [law]
  let seed := fun (k : R.Y × W) (b : W) => (k.1,k.2,b)
  letI : DecidableEq (C p.chalLen) := fun a b => Fintype.decidablePiFintype a b
  apply IDForkDom.compare views (uniformWord A.time) seed (IDNamedFork.pass R p J A) (extractPass R p J) rfl finish
  intro k hk b hb v u j win again _
  let s := seed k b
  have f := IDHostWitness.successful r L R p J A s v u j (BitString.length_of_mem_support_uniformList hb)
    ((Cascade.PacketRoute.field_len _ _ (List.mem_cons_self ..)).trans (fits k hk)) win again
  have key := (valid R p J A s v j (IDNamedFork.pass R p J A s v).2 (Prod.ext win rfl)).1
  unfold finish extractPass
  change _=(i.E.run (IDHostRandom.payload i s.2.1 s.2.2 (paramsWord R p) (R.encY s.1) v u)).map _
  rw [f]
  let a := (IDNamedFork.pass R p J A s v).2
  let b₂ := (IDNamedFork.pass R p J A s (Forking.splice j v u)).2
  change (extract p J a.key a.t a.c a.z b₂.c b₂.z).map (fun w => decide (R.IsWitWord w a.key))=
    (extract p J a.key a.t a.c a.z b₂.c b₂.z).map (fun w => decide (R.IsWitWord w s.1))
  exact congrArg (fun y => (extract p J a.key a.t a.c a.z b₂.c b₂.z).map (fun w => decide (R.IsWitWord w y))) key
end Foundations.IDSampledSecurity
