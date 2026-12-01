import Definitions.Def_Foundations_BonehBoyenOnlineSchedule
import Definitions.Def_Foundations_BonehBoyenNativeForgery

/-! # Presampled denominator slots in the native adaptive forgery game
A single queue of Q ideal nonzero denominators suffices, even when signing
queries depend on all earlier signatures. The final verify call uses the
adversary's actual public key and complete journal. The only change in mass
from the installed finite-clock signer is its existing modular sampling loss.
-/
namespace Foundations.BonehBoyen.NativeDenominators
open SigabaNeo SigabaNeo.Lattices.Algo Cslib AdaptiveForgery NativeForgery

open OnlineSchedule
variable {F : Type}
theorem step (p : Signature.Params) (μ : PMF F) (Q : ℕ) (ans : Word → F → Word)
    (q : Port) (l : Journal) :
    (oracle p Q (fun w => μ.map (ans w)) q l).bind (fun z => (reserve μ Q z.2).map (z.1,·)) =
      (reserve μ Q l).bind (queue p ans q) := by
  by_cases ok : Signature.IsMsg p q.2
  · by_cases room : l.length<Q
    · have n : Q-l.length=(Q-(l.length+1))+1 := by omega
      simp only [oracle,ok,room,and_self,ite_true,PMF.bind_map,reserve,PMF.map_comp,
        Function.comp_def,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
      rw [n,draws,PMF.bind_bind]
      simp [PMF.bind_map,queue,ok,PMF.map_comp,Function.comp_def,PMF.map,PMF.bind_bind]
    · have full : Q-l.length=0 := by omega
      simp [oracle,ok,room,reserve,full,draws,queue]
  · simp [oracle,ok,reserve,PMF.bind_map,queue,PMF.map,Function.comp_def]

theorem adaptive (p : Signature.Params) (μ : PMF F) (Q : ℕ) (ans : Word → F → Word)
    (A : Machine 1) (input : Word) :
    (A.runWith (oracle p Q (fun w => μ.map (ans w))) input []).bind
      (fun z => (reserve μ Q z.2).map (z.1,·)) =
      (draws μ Q).bind fun xs => A.runWith (queue p ans) input ([],xs) := by
  have law := ProbOracleComp.runWith_simulation _ _ _ (step p μ Q ans) (A.machine.runOracle A.time input) []
  exact law.trans (by simp [reserve,PMF.bind_map,Function.comp_def,Machine.runWith])

def answer (g : Group) (x : Key g) (w : Word) (d : ℕ) :=
  let r := subScalar g d (x.a.val+val w)*inverse g x.b.val%g.q
  SignMachine.signature g r (g.curve.smul (inverse g d) x.H)

noncomputable def queued (g : Group) (p : Signature.Params) (I : Impl Signature.sig)
    (D : PMF (Key g)) (Q : ℕ) (A : Machine 1) : PMF Signature.Outcome :=
  D.bind fun x => (OnlineSchedule.draws (nonzeroScalar g) Q).bind fun ds =>
    (A.runWith (OnlineSchedule.queue p (answer g x)) (encodeTuple [Signature.paramsWord p,x.pk]) ([],ds)).bind
      fun z => verdict p I x.pk (z.1,z.2.1)

theorem exact_game (g : Group) (p : Signature.Params) (I : Impl Signature.sig)
    (D : PMF (Key g)) (Q : ℕ) (A : Machine 1) :
    idealGame g p I D Q A=queued g p I D Q A := by
  unfold idealGame queued
  congr 1;funext x
  have one (w : Word) : ideal g x.a x.b x.H w=(nonzeroScalar g).map (answer g x w) := by
    simp [ideal,BB.sign,answer,PMF.map_bind,PMF.map,Function.comp_def]
  let input := encodeTuple [Signature.paramsWord p,x.pk]
  have joint := Foundations.BonehBoyen.NativeDenominators.adaptive p (nonzeroScalar g) Q (answer g x) A input
  have post := congrArg (fun μ : PMF (Word × Journal × List ℕ) =>
    μ.bind fun z => verdict p I x.pk (z.1,z.2.1)) joint
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def] at post
  rw [funext one]
  simpa only [OnlineSchedule.reserve,PMF.bind_map,Function.comp_def,PMF.bind_const,input] using post

theorem strong (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (I : Impl Signature.sig) (l t Q : ℕ)
    (hi : I.machine .sign=(RandomSigner.stage g (Signature.paramsWord p).length l t).M)
    (hl : l≤g.q.log2) (lens : ∀ m, Signature.IsMsg p m → m.length=l)
    (D : PMF (Key g)) (gen : Signature.keyGen p I=D.map (wire g))
    (red : ∀ x ∈ D.support, CurvePoint.reduced g.curve x.H) (A : Machine 1) :
    prob (Signature.forgeExp p I (some Q) A) (Signature.StronglyWins p) ≤
      (1+((g.q-1 : ℕ):ℝ)/2^t)^Q * prob (queued g p I D Q A) (Signature.StronglyWins p) := by
  rw [←exact_game]
  exact NativeForgery.strong g hv hq p I l t Q hi hl lens D gen red A
end Foundations.BonehBoyen.NativeDenominators
