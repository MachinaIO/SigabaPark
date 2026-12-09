import Definitions.Def_Foundations_BLSAggregatePossession

/-! # Exact joint output and state law for the aggregate forger's native oracle bank -/
namespace Foundations.BLSAggregatePublic
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSRecognition BLSArithmetic BLSAggregateROM
open BLSAggregateClient BLSSimulation
open BLSAggregateSetup (state)
open BLSAggregatePortRoutes (reject)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
abbrev S := BLSSharedHost.State I (Idx P I) P
def enc (a b : Scalar P) (pk : Key P) (x : Word) (Q : ℕ) (s : S (I:=I) P) :=
  state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) (BLSQuotaRefinement.quota Q s.1) (BLSAggregateSample.table P code s.2)
noncomputable def oracle (pop : Bool) (Q t : ℕ) (pk : Key P) (a b : Scalar P) :=
  BLSSharedHost.step P (BLSBoundedReduction.entries P Q t) (handler P code pop Q pk (point P a.val) (point P b.val))

noncomputable def port (K : Subgroup P) (R : Message code) (pop : Bool) (Q t L N B : ℕ)
    (o : Fin (if pop then 3 else 2)) :=
  if o.val=0 then (BLSAggregatePorts.machine P code K R pop false Q t L N B).M
  else if o.val=1 then (BLSAggregatePorts.machine P code K R pop true Q t L N B).M
  else (BLSAggregatePossession.machine P K Q t L N B).M

theorem masked (pop : Bool) (pk k : Key P) (a b : Scalar P) (e : Entry P) :
    BLSTableReply.reply P true a (if pop || decide (k.val=pk.val) then b else 0) e =
      hashWord P (point P b.val) ((pop || decide (k=pk)) && e.1) e.2 := by
  by_cases h : k=pk
  · subst k; simp [BLSTableReply.reply]
  · have hv : k.val≠pk.val := fun e => h (Subtype.ext e)
    cases pop <;> simp [BLSTableReply.reply,h,hv,hashWord_eq,exponent]
    change hashWord P (point P (0 : Scalar P).val) e.1 e.2 = _
    rw [hashWord_eq];simp [exponent]

theorem hash_serving (pop : Bool) (Q t : ℕ) (pk k : Key P) (a b : Scalar P) (m x : Word)
    (s : S (I:=I) P) :
    BLSAggregatePorts.serving P code pop true Q t pk k a b m x (BLSQuotaRefinement.quota Q s.1) s.2 =
    (ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (match decodeBy code m with
      | none => pure []
      | some i => call P pop pk (point P b.val) k i) s.2).map
        (fun z => encodeTuple [z.1,enc P code a b pk x Q (s.1,z.2)]) := by
  cases h : decodeBy code m with
  | none => simp [BLSAggregatePorts.serving,h,ProbOracleComp.runWith_pure,reject,enc]
  | some i =>
    simp only [BLSAggregatePorts.serving,h,call,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,
      PMF.map_bind,PMF.pure_map,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,ite_true]
    rw [←PMF.bind_pure_comp]
    apply congrArg _
    funext z
    simp only [Function.comp_apply,masked,enc]

theorem sign_step (pop : Bool) (Q t : ℕ) (pk : Key P) (a b : Scalar P) (w x : Word) (s : S (I:=I) P)
    (o : Fin (if pop then 3 else 2)) (ho : o.val=0) :
    BLSAggregatePorts.semantic P code pop false Q t pk a b w x (BLSQuotaRefinement.quota Q s.1) s.2 =
      (oracle P code pop Q t pk a b (o,w) s).map (fun z => encodeTuple [z.1,enc P code a b pk x Q z.2]) := by
  simp only [oracle,BLSSharedHost.step,BLSAggregateClient.handler,ho,ite_true,BLSAggregatePorts.semantic,Bool.false_and,
    Bool.false_eq_true,ite_false,BLSAggregatePorts.serving,PMF.map_comp,Function.comp_def]
  cases h : decodeBy code w with
  | none => simp [h,ProbOracleComp.runWith_pure,enc,reject]
  | some i =>
    by_cases hq : s.1.length<Q
    · have tok : (BLSQuotaRefinement.quota Q s.1).isEmpty=false := by simp [BLSQuotaRefinement.quota];omega
      simp only [hq,ite_true,tok,Bool.and_false,Bool.false_eq_true,ite_false,ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure,PMF.map_bind,PMF.pure_map]
      rw [←PMF.bind_pure_comp]
      apply congrArg _
      funext z
      simp [BLSTableReply.reply,enc,BLSQuotaRefinement.token_step Q s.1 i hq]
    · have tok : BLSQuotaRefinement.quota Q s.1=[] := by simp [BLSQuotaRefinement.quota,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hq)]
      simp [hq,tok,ProbOracleComp.runWith_pure,reject,enc]

theorem hash_step (pop : Bool) (Q t : ℕ) (pk : Key P) (a b : Scalar P) (w x : Word) (s : S (I:=I) P)
    (o : Fin (if pop then 3 else 2)) (ho : o.val=1) :
    BLSAggregatePorts.semantic P code pop true Q t pk a b w x (BLSQuotaRefinement.quota Q s.1) s.2 =
      (oracle P code pop Q t pk a b (o,w) s).map (fun z => encodeTuple [z.1,enc P code a b pk x Q z.2]) := by
  simp only [oracle,BLSSharedHost.step,BLSAggregateClient.handler,ho,one_ne_zero,ite_false,ite_true,ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure,PMF.map_comp,PMF.map_bind,PMF.pure_map,Function.comp_def]
  apply Eq.trans _ (PMF.bind_pure_comp (fun z : Word × BLSAggregateSample.Dict (I:=I) P => encodeTuple [z.1,enc P code a b pk x Q (s.1,z.2)]) (ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (BLSAggregateClient.hash P code pop pk (point P b.val) w) s.2)).symm
  cases pop
  · simp only [BLSAggregatePorts.semantic,BLSAggregateClient.hash,Bool.not_false,Bool.and_self,ite_true,Bool.false_eq_true,ite_false]
    cases h : decodeArgs 2 w with
    | none => simp [ProbOracleComp.runWith_pure,enc,reject]
    | some args =>
      rcases args with _|⟨kw,_|⟨m,_|⟨e,es⟩⟩⟩ <;> simp only [ProbOracleComp.runWith_pure,PMF.pure_map]
      all_goals first | rfl | skip
      cases hk : readKey P kw with
      | none => cases decodeBy code m <;> simp [ProbOracleComp.runWith_pure,enc,reject]
      | some k =>
        have H := hash_serving P code false Q t pk k a b m x s
        cases hm : decodeBy code m <;> simpa only [hm] using H
  · simp only [BLSAggregatePorts.semantic,BLSAggregateClient.hash,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false,ite_true]
    have H := hash_serving P code true Q t pk pk a b w x s
    cases h : decodeBy code w <;> simpa only [h] using H

theorem run (K : Subgroup P) (R : Message code) (pop : Bool) (Q t L N B : ℕ)
    (pk : Key P) (a b : Scalar P) (w x : Word) (s : S (I:=I) P) (o : Fin (if pop then 3 else 2))
    (bound : ∀ i,(code i).length≤L) (hn : s.2.length<N)
    (h : (encodeTuple [w,enc P code a b pk x Q s]).length≤B) :
    (port P code K R pop Q t L N B o).run (encodeTuple [w,enc P code a b pk x Q s]) =
      (oracle P code pop Q t pk a b (o,w) s).map (fun z => encodeTuple [z.1,enc P code a b pk x Q z.2]) := by
  by_cases hs : o.val=0
  · simp only [port,hs,ite_true]
    exact (BLSAggregatePorts.run P code K R pop false Q t L N B pk a b w x _ s.2 bound hn h).trans
      (sign_step P code pop Q t pk a b w x s o hs)
  by_cases hh : o.val=1
  · simp only [port,hs,hh,ite_false,ite_true]
    exact (BLSAggregatePorts.run P code K R pop true Q t L N B pk a b w x _ s.2 bound hn h).trans
      (hash_step P code pop Q t pk a b w x s o hh)
  simp only [port,hs,hh,ite_false]
  apply (BLSAggregatePossession.run P code K Q t L N B pk a b w x _ s.2 bound hn.le h).trans
  simp only [oracle,BLSSharedHost.step,BLSAggregateClient.handler,hs,hh,ite_false,PMF.map_comp,Function.comp_def]
  cases hkey : readKey P w with
  | none => simp [ProbOracleComp.runWith_pure,enc,reject]
  | some k =>
    simp only [popSample,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,
      PMF.bind_bind,PMF.pure_bind,PMF.map_bind,PMF.pure_map]
    rw [←PMF.bind_pure_comp]
    apply congrArg _
    funext z
    by_cases e : k=pk
    · subst k; simp only [decide_true,not_true_eq_false,decide_false,Bool.not_true,ne_eq,enc,Function.comp_apply]
    · have ne : k.val≠pk.val := fun h => e (Subtype.ext h)
      simp only [e,ne,decide_false,Bool.not_false,ne_eq,not_false_eq_true,decide_true,Function.comp_apply,enc]

end Foundations.BLSAggregatePublic
