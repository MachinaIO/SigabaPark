import Definitions.Def_Foundations_EncryptThenSignCCA
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-! # The first-discrepancy bound for encrypt-then-sign confidentiality

Boneh–Shoup Theorem 13.8. The actual game forbids exact challenge replays.
The modified game forbids reuse of a challenge encryption component. The
flag is raised precisely on an observable difference between their protected
decryption answers. Both games retain the complete challenge signatures. -/
namespace Foundations.EncryptThenSignDifference
open Cslib EncryptThenSignIntegrity
open EncryptThenSignCCA (allowed modified handler host)
abbrev Q := EncryptThenSignCCA.Q
abbrev Reply := EncryptThenSignCCA.Reply

def decrypt (K : Keys) (strong : Bool) (ct : CT) (l : List CT) :=
  if (if strong then ct.1 ∈ l.map Prod.fst else ct∈l) then none else openCT K true K.s K.pkS ct

noncomputable def step (K : Keys) (b strong : Bool) : (q : Q) → StateT (List CT) PMF (Reply q)
  | .inl (m,n),l => if allowed K m n then
      (encrypt K true K.r K.pkE (if b then n else m)).map (fun ct => (some ct,ct::l))
    else PMF.pure (none,l)
  | .inr (.inl ct),l => PMF.pure (decrypt K strong ct l,l)
  | .inr (.inr q),l => (modified K b (.inr (.inr q)) []).map (fun z => (z.1,l))

def raised (K : Keys) : Q → List CT → Bool
  | .inr (.inl ct),l => decide (decrypt K false ct l ≠ decrypt K true ct l)
  | _,_ => false

noncomputable def kernel (K : Keys) (b strong : Bool) (q : Q) (l : List CT) :=
  (step K b strong q l).map fun z => (z.1,(z.2,raised K q l))

theorem same (K : Keys) (b : Bool) :
    ProbOracleComp.IdenticalUntilBad (OracleComp.withBadFlag (kernel K b false))
      (OracleComp.withBadFlag (kernel K b true)) OracleComp.FlagBad := by
  apply ProbOracleComp.identicalUntilBad_withBadFlag
  intro q l a l'
  rcases q with ⟨m,n⟩ | ct | ⟨x,y,pk,m⟩ | ⟨y,x,pk,ct⟩
  · rfl
  · by_cases h : decrypt K false ct l=decrypt K true ct l <;>
      simp [kernel,step,raised,h,PMF.pure_apply]
  · rfl
  · rfl

theorem forget (K : Keys) (b strong : Bool) (A : ProbOracleComp Reply Bool) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (kernel K b strong)) A ([],false)).map
      (Prod.map id Prod.fst) = ProbOracleComp.runWith (step K b strong) A [] := by
  apply ProbOracleComp.runWith_withBadFlag_map_fst
  intro q l
  simp [kernel,PMF.map_comp,Function.comp_def,Prod.map_def]; exact PMF.map_id _

theorem project (K : Keys) (b : Bool) (q : Q) (l : List CT) :
    (step K b true q l).map (fun z => (z.1,z.2.map Prod.fst)) =
      modified K b q (l.map Prod.fst) := by
  rcases q with ⟨m,n⟩ | ct | ⟨x,y,pk,m⟩ | ⟨y,x,pk,ct⟩
  · by_cases h : allowed K m n <;> simp [step,modified,h,PMF.map_comp,Function.comp_def]
  · simp [step,decrypt,modified]
  · cases h : K.validI y && K.validM m && !(x && decide (y=K.r)) <;>
      simp only [step,modified,h,Bool.false_eq_true,ite_false,ite_true,PMF.pure_map,PMF.map_comp,Function.comp_def]
  · simp [step,modified]

noncomputable def bad (K : Keys) (b : Bool) (A : ProbOracleComp Reply Bool) :=
  ((ProbOracleComp.runWith (OracleComp.withBadFlag (kernel K b false)) A ([],false)).toOuterMeasure
    {x | OracleComp.FlagBad x.2}).toReal

theorem difference (K : Keys) (b : Bool) (A : ProbOracleComp Reply Bool) :
    |(((ProbOracleComp.runWith (step K b false) A []).map Prod.fst) true).toReal -
     (((ProbOracleComp.runWith (host K b) (ProbOracleComp.simulate (handler K) A) []).map Prod.fst) true).toReal|
      ≤ bad K b A := by
  have h := (same K b).abs_sub_le A ([],false) (fun z => PMF.pure z.1) true
  have marg (s : Bool) : ((ProbOracleComp.runWith (OracleComp.withBadFlag (kernel K b s)) A ([],false)).map Prod.fst) =
      (ProbOracleComp.runWith (step K b s) A []).map Prod.fst := by
    rw [←forget K b s A,PMF.map_comp]; rfl
  have hm := ProbOracleComp.runWith_map_state _ _ (List.map Prod.fst) (project K b) A []
  have hm' := congrArg (PMF.map Prod.fst) hm
  simp only [PMF.map_comp,List.map_nil] at hm'
  rw [EncryptThenSignCCA.simulation,←hm']
  change |(((ProbOracleComp.runWith (step K b false) A []).map Prod.fst) true).toReal -
    (((ProbOracleComp.runWith (step K b true) A []).map Prod.fst) true).toReal| ≤ _
  rw [←marg false,←marg true]
  exact h

theorem fresh_signature (K : Keys) (ct : CT) (log : List Signed)
    (h : raised K (.inr (.inl ct)) (recipientLog K log)=true) :
    ((ct.1,K.r),ct.2)∉log ∧ K.verify K.pkS (ct.1,K.r) ct.2=true := by
  apply EncryptThenSignCCA.discrepancy K ct log
  simpa [raised,decrypt] using h

end Foundations.EncryptThenSignDifference
