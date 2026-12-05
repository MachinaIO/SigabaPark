import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import Definitions.Def_Foundations_SigmaNativeProbeCapture
import Definitions.Def_Foundations_Impl_EtM

/-! The active ID oracle retires a live prover handle even on a wrong-width
challenge. Simulate that operation through the Sigma prover oracle by issuing
a legal dummy challenge and erasing the reply. The ID responder must return
the empty word on these inputs. Noncanonical and unallocated handles retain
the exact original behavior. -/
namespace Foundations.SigmaActiveRetirement
open SigabaNeo Cslib SigmaProtocol
abbrev W := List Bool
abbrev S := List (Option W)
abbrev Q := Fin 2 × W
noncomputable def trans (p : SigmaProtocol.Params) (q : Q) : Q × Bool :=
  if q.1=0 then (q,false) else
  match decodeArgs 2 q.2 with
  | some [iw,c] => if iw=unary iw.length ∧ ¬ IsChal p c then
      ((1,encodeTuple [iw,List.replicate p.chalLen false]),true) else (q,false)
  | _ => (q,false)
noncomputable def lowered (p : SigmaProtocol.Params) (O : Q → StateT S PMF W) (q : Q) (s : S) :=
  (O (trans p q).1 s).map fun r => (if (trans p q).2 then [] else r.1,r.2)
noncomputable def direct (p : ID.Params) (I : Impl ID.sig) (sk : W) (q : Q) (ss : S) :=
  (ID.oracle p I ID.Attack.active [] sk (if q.1=0 then 1 else 2,q.2) {provers:=ss}).map fun r => (r.1,r.2.provers)
structure Laws (p : ID.Params) (I : Impl ID.sig) (sk : W) (R : Relation) (s : SigmaProtocol.Params)
    (J : Impl SigmaProtocol.sig) (x : R.X) (y : R.Y) : Prop where
  first : ID.prove1 p I sk=SigmaProtocol.commit (R:=R) s J x y
  answer : ∀ st c,IsChal s c → ID.prove2 p I sk st c=SigmaProtocol.respond (R:=R) s J x y st c
  reject : ∀ st c,¬IsChal s c → ID.prove2 p I sk st c=PMF.pure []
theorem exact_step (p : ID.Params) (I : Impl ID.sig) (sk : W) (R : Relation) (s : SigmaProtocol.Params)
    (J : Impl SigmaProtocol.sig) (x : R.X) (y : R.Y) (h : Laws p I sk R s J x y) (q : Q) (ss : S) :
    direct p I sk q ss=lowered s (wiOracle R s J x y) q ss := by
  obtain ⟨o,w⟩ := q
  fin_cases o
  · simp [direct,lowered,trans,ID.oracle,ID.Attack.active,wiOracle,PMF.map_comp,Function.comp_def,h.first]
  · simp only [direct,lowered,trans,(by decide : (1:Fin 2)≠0),ite_false]
    generalize hh : decodeArgs 2 w=args
    rcases args with _|⟨_|⟨iw,_|⟨c,_|⟨d,tail⟩⟩⟩⟩
    all_goals try simp [ID.oracle,ID.Attack.active,wiOracle,hh]
    by_cases idx : iw=unary iw.length
    · have validIndex : (iw=unary iw.length) ↔ True := iff_true_intro idx
      by_cases ch : IsChal s c
      · cases slot : ss[iw.length]?.getD none <;>
          simp [ID.oracle,ID.Attack.active,wiOracle,hh,validIndex,ch,ID.decodeIndex,List.getD,slot,h.answer,PMF.map_comp,Function.comp_def]
      · have good : IsChal s (List.replicate s.chalLen false) := by simp [IsChal]
        cases slot : ss[iw.length]?.getD none <;>
          simp [ID.oracle,ID.Attack.active,wiOracle,hh,validIndex,ch,ID.decodeIndex,List.getD,slot,h.reject,PMF.map_comp,Function.comp_def,
            EtM.decodeArgs_pair,good,PMF.map_const,Function.const_def]
    · cases slot : ss[iw.length]?.getD none <;>
        simp [ID.oracle,ID.Attack.active,wiOracle,hh,idx,ID.decodeIndex,List.getD,slot]
noncomputable def handler (s : SigmaProtocol.Params) (q : Q) : ProbOracleComp SigmaNativeProbeCapture.Spec W :=
  (fun r => if (trans s q).2 then [] else r) <$> ProbOracleComp.query (spec:=SigmaNativeProbeCapture.Spec) (trans s q).1
theorem probe {R : Relation} (s : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (p : ID.Params) (I : Impl ID.sig) (sk : W) (x : R.X) (y : R.Y) (laws : Laws p I sk R s J x y)
    {α : Type} (P : ProbOracleComp SigmaNativeProbeCapture.Spec α) (ss : S) :
    ProbOracleComp.runWith (direct p I sk) P ss =
      ProbOracleComp.runWith (wiOracle R s J x y) (ProbOracleComp.simulate (handler s) P) ss := by
  rw [ProbOracleComp.runWith_simulate]
  congr 1
  funext q st
  rw [exact_step p I sk R s J x y laws]
  simp [handler,lowered,Prod.map,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query]
  congr 1
theorem private_view {R : Relation} (s : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (zk : SpecialHVZK R s J) (p : ID.Params) (I : Impl ID.sig) (l r : W) (a b : R.X) (y : R.Y)
    (la : Laws p I l R s J a y) (lb : Laws p I r R s J b y) (ha : R.rel a y) (hb : R.rel b y)
    (A : Machine 5) (input : W) :
    SigmaNativeProbeCapture.sampled A input (direct p I l)=SigmaNativeProbeCapture.sampled A input (direct p I r) := by
  unfold SigmaNativeProbeCapture.sampled
  apply congrArg (PMF.bind _)
  funext bits
  unfold SigmaNativeProbeCapture.view
  rw [probe s J p I l a y la,probe s J p I r b y lb]
  exact SigmaConcurrent.run_eq s J a y zk b ha hb _ [] (by simp)
end Foundations.SigmaActiveRetirement
