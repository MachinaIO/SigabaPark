import Definitions.Def_Foundations_IDHostRandom
import Definitions.Def_Foundations_IDNativeOutput
/-! # A uniform closed witness machine for the named repeated-verifier game -/
namespace Foundations.IDHostWitness
open SigabaNeo Cslib Turing.MultiTapeTM SigmaProtocol MerkleBounds IDNamedFork
open IDHostRandom (payload)
noncomputable def build (A : Machine 1) (r h L : ℕ) (J : Impl sig) : IDHostRandom.Arg :=
  ⟨A,r,h,L,IDNativeOutput.machine (J.machine Alg.extract) false 0⟩
theorem uniform : ∃ K d : ℕ,∀ (A : Machine 1) r h L (J : Impl sig),
    (IDHostRandom.machine (build A r h L J)).cost≤K*(A.cost+r+h+L+(J.machine Alg.extract).cost+1)^d := by
  let z := fun i : IDHostRandom.Arg => IDHostRandom.size i
  have raw : Poly z (fun i => i.E.cost) := linear (by intro i;unfold z IDHostRandom.size;omega)
  obtain ⟨K,d,H⟩ := IDNativeOutput.uniform false 0
  have decoded := ((const K).mul ((raw.add (const 1)).pow d)).of_le (fun i => H i.E)
  have rest : Poly z (fun i => i.A.cost+i.r+i.h+i.L) := linear (by intro i;unfold z IDHostRandom.size;omega)
  obtain ⟨U,n,b⟩ := IDHostRandom.uniform
  obtain ⟨C,D,hh⟩ := (const U).mul ((((rest.add decoded).add (const 1))).pow n)
  exact ⟨C,D,fun A r h L J => (b (build A r h L J)).trans (hh ⟨A,r,h,L,J.machine Alg.extract⟩)⟩
theorem extract_run (A : Machine 1) (r L : ℕ) (R : Relation) (p : Params) (J : Impl sig)
    (y : R.Y) (t c z d w : W) :
    (build A r p.chalLen L J).E.run (encodeTuple [paramsWord R p,R.encY y,t,c,z,d,w])=extract p J y t c z d w := by
  rw [extract,out1,Impl.run,PMF.map_comp]
  exact IDNativeOutput.execution _ false 0 _
open Classical in
theorem nomination {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (A : Machine 1)
    (s : R.Y × W × W) (v : Fin r → C p.chalLen) (j : Fin r)
    (hit : (pass R p J A s v).1=some j) :
    IDRepeatedHost.readSlot (evaluate A s.2.1 s.2.2 v).1=some (j,(pass R p J A s v).2.z) := by
  unfold IDNamedFork.pass at *
  dsimp only at *
  split at hit
  · contradiction
  next k z h =>
    rw [h];dsimp only
    split at hit
    · cases Option.some.inj hit;rfl
    · contradiction
open Classical in
theorem successful (r L : ℕ) (R : Relation) (p : Params) (J : Impl sig) (A : Machine 1)
    (s : R.Y × W × W) (v u : Fin r → C p.chalLen) (j : Fin r)
    (hb : s.2.2.length=A.time) (hx : s.2.1.length≤L)
    (win : (pass R p J A s v).1=some j)
    (again : (pass R p J A s (Probability.Forking.splice j v u)).1=some j) :
    let i := build A r p.chalLen L J
    let a := (pass R p J A s v).2
    let b := (pass R p J A s (Probability.Forking.splice j v u)).2
    i.E.run (payload i s.2.1 s.2.2 (paramsWord R p) (R.encY s.1) v u)=extract p J a.key a.t a.c a.z b.c b.z := by
  intro i a b
  have lc := IDHostRandom.srcFits i s.2.2 s.2.1 hb hx
  let sample := IDHostRandom.sample i s.2.1 s.2.2 v u lc
  have h₁ := nomination R p J A s v j win
  have h₂ := nomination R p J A s _ j again
  have eq : IDHostSchedule.mix sample=Probability.Forking.splice j v u := IDHostTranscript.mixture sample j a.z h₁
  have second : IDRepeatedHost.readSlot (evaluate A s.2.1 s.2.2 (IDHostSchedule.mix sample)).1=some (j,b.z) := eq ▸ h₂
  have sel := IDHostTranscript.selected (IDHostRandom.cfg i) sample (paramsWord R p) (R.encY s.1) j a.z b.z h₁ second
  have expand : payload i s.2.1 s.2.2 (paramsWord R p) (R.encY s.1) v u=IDHostPost.args i.r (IDHostExtract.saved (IDHostRandom.cfg i) sample (paramsWord R p) (R.encY s.1)) := dif_pos lc
  rw [expand]
  have vl := valid R p J A s v j a (Prod.ext win rfl)
  have vr := valid R p J A s _ j b (Prod.ext again rfl)
  change i.E.run (IDHostPost.args (IDHostRandom.cfg i).pass.r (IDHostExtract.saved (IDHostRandom.cfg i) sample _ _))=_
  rw [sel,vl.1,vl.2.1,vl.2.2.1,vr.2.1]
  simp only [Probability.Forking.splice,lt_irrefl,ite_false]
  exact extract_run A r L R p J s.1 _ _ _ _ _
end Foundations.IDHostWitness
