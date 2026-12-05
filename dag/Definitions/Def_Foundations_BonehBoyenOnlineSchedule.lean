import Definitions.Def_Foundations_BonehBoyenExceptionalSchedule
import Definitions.Def_Foundations_BonehBoyenAdaptiveForgery

/-! # Adaptive consumption of independently scheduled BB roots
Legal signing calls consume one slot. Invalid calls and exhaustion leave
the schedule untouched. For the ordinary orientation, translating sampled
denominators into roots gives the complete online signing distribution.
A uniform multiplicative blind restores the honest independent base
exponent whenever the schedule polynomial does not vanish.
-/
namespace Foundations.BonehBoyen.OnlineSchedule
open Cslib SigabaNeo
open AdaptiveForgery
variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

noncomputable def draws (μ : PMF F) : ℕ → PMF (List F)
  | 0 => PMF.pure []
  | n+1 => μ.bind (fun x => (draws μ n).map (x::·))

noncomputable def reserve (μ : PMF F) (Q : ℕ) (l : Journal) :=
  (draws μ (Q-l.length)).map (l,·)

noncomputable def queue (p : Signature.Params) (answer : Word → F → Word)
    (q : Port) (s : Journal × List F) : PMF (Word × Journal × List F) :=
  if Signature.IsMsg p q.2 then match s.2 with
    | [] => PMF.pure ([],s)
    | x::xs => let w := answer q.2 x; PMF.pure (w,s.1++[(q.2,w)],xs)
  else PMF.pure ([],s)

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

def ordinary (a δ h : F) (B : G) (read : Word → F) (enc : F × G → Word) (m : Word) (d : F) :=
  enc ((d-a-read m)/δ,(h/d) • B)
def programmed (a δ h : F) (B : G) (read : Word → F) (enc : F × G → Word) (m : Word) (u : F) :=
  enc (RootSchedule.response false δ (read m) u ((h/(a+u)) • B))

theorem translated (p : Signature.Params) (den : PMF F) (Q : ℕ) (a δ h : F) (B : G)
    (read : Word → F) (enc : F × G → Word) (A : Machine 1) (pk : Word) :
    let μ := den.map (fun d => d-a)
    let input := encodeTuple [Signature.paramsWord p,pk]
    (A.runWith (oracle p Q (fun m => den.map (ordinary a δ h B read enc m))) input []).bind
      (fun z => (reserve μ Q z.2).map (z.1,·)) =
      (draws μ Q).bind fun xs => A.runWith (queue p (programmed a δ h B read enc)) input ([],xs) := by
  dsimp only
  have law (m : Word) : (den.map (fun d => d-a)).map (programmed a δ h B read enc m) =
      den.map (ordinary a δ h B read enc m) := by
    rw [PMF.map_comp]
    congr 1;funext d
    simp [ordinary,programmed,RootSchedule.response,Function.comp_def]
  simpa only [law] using adaptive p (den.map (fun d => d-a)) Q (programmed a δ h B read enc) A
    (encodeTuple [Signature.paramsWord p,pk])

theorem blind [Fintype F] (us : List F) (a : F) (ok : -a∉us) :
    (Probability.PMF.uniformOfFintype F).map (fun b => b*ExceptionalSchedule.value us a) =
      Probability.PMF.uniformOfFintype F :=
  Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulRight₀ _ (fun h => ok ((ExceptionalSchedule.zero_iff us a).mp h)))

end Foundations.BonehBoyen.OnlineSchedule
