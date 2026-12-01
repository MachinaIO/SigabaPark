import Definitions.Def_Foundations_BLSAggregateAccess
import Definitions.Def_Foundations_BLSAggregatePublicSpace
import Definitions.Def_Foundations_BLSAggregateTableSpace
/-! # Fuel-bounded persistent host for an aggregate BLS forger -/
namespace Foundations.BLSAggregateHost
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSArithmetic BLSRecognition BLSGroupROM BLSAggregateROM BLSAggregateClient
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
def ops (pop : Bool) := if pop then 3 else 2
def read := 2*(BLSSingleCapacity.k P+BLSSingleCapacity.n P)+2
def count (g : ℕ) := 2*g+1
def dict (g M : ℕ) := count g + 3*M
def inner (Q L g : ℕ) := 2*(read P+BLSSingleCapacity.k P+2*BLSSingleCapacity.n P+Q+
  count g*(2*BLSRecognizedLookup.entryBound P (BLSAggregateIndex.width P L)+1))+6
def cap (Q L g : ℕ) := 2*(g+inner P Q L g)+2
def packet (Q L g : ℕ) := 2*(g+1+cap P Q L g)+2
def inv (g : ℕ) (s : ℕ × BLSAggregatePublic.S (I:=I) P) := s.1≤g ∧ 2*s.1+s.2.2.length≤count g
def E (a b : Scalar P) (pk : Key P) (x : Word) (Q : ℕ) (s : ℕ × BLSAggregatePublic.S (I:=I) P) :=
  BLSFuelMachine.envelope s.1 (BLSAggregatePublic.enc P code a b pk x Q s.2)
noncomputable def ports (K : Subgroup P) (R : Message code) (pop : Bool) (Q t L g : ℕ) (o : Fin (ops pop)) :=
  BLSAggregatePublic.port P code K R pop Q t L (count g+1) (packet P Q L g) o
noncomputable def physical (K : Subgroup P) (R : Message code) (pop : Bool) (Q t L g : ℕ) : Fin (ops pop+1) → Machine :=
  Fin.lastCases (BLSAggregateAccess.fetch (packet P Q L g)).M
    (fun o => (BLSFuelMachine.wrap (packet P Q L g) (ports P code K R pop Q t L g o)).M)
noncomputable def guarded (pop : Bool) (Q t : ℕ) (pk : Key P) (a b : Scalar P) :=
  BLSFuel.port (BLSAggregatePublic.oracle P code pop Q t pk a b) (fun _ => [])
noncomputable def O (pop : Bool) (Q t : ℕ) (pk : Key P) (a b : Scalar P) (x : Word) (q : Fin (ops pop+1) × Word) :
    StateT (ℕ × BLSAggregatePublic.S (I:=I) P) PMF Word :=
  Fin.lastCases (fun s => PMF.pure (x,s)) (fun j => guarded P code pop Q t pk a b (j,q.2)) q.1
theorem initial (pop : Bool) (Q t : ℕ) (pk : Key P) (a : Scalar P) (z)
    (hz : z∈(ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (start P pop pk (point P a.val)) []).support) :
    z.1.length≤read P ∧ z.2.length≤1 := by
  simp only [start,popSample,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,
    PMF.bind_bind,PMF.pure_bind,PMF.mem_support_bind_iff,PMF.support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨e,he,rfl⟩ := hz
  have ht := BLSAggregateLoadRow.growth P Q t (.inr pk) [] e he
  have hk := BLSAggregateIndex.key_len P pk
  have hc := CurvePoint.point_len P.val.curve (P.val.curve.smul e.1.2.val (point P a.val))
  constructor
  · cases pop <;> simp only [Bool.false_eq_true,ite_false,ite_true,PRFMAC.length_two,read,BLSSingleCapacity.k,BLSSingleCapacity.n,CurvePoint.size] at * <;> omega
  · exact ht
theorem fits (Q L g : ℕ) (a b : Scalar P) (pk : Key P) (x : Word) (s : ℕ × BLSAggregatePublic.S (I:=I) P)
    (len : ∀ i,(code i).length≤L) (hx : x.length≤read P) (hs : inv P g s) :
    (BLSAggregatePublic.enc P code a b pk x Q s.2).length ≤ inner P Q L g ∧ (E P code a b pk x Q s).length≤cap P Q L g := by
  obtain ⟨hg,ht⟩ := hs
  have table := BLSAggregateTableSpace.table P code L (count g) s.2.2 len (by omega)
  have hk := BLSAggregateIndex.key_len P pk
  have ha : (P.val.g1 a.val).length=BLSSingleCapacity.n P := CurvePoint.point_len .. 
  have hb : (P.val.g1 b.val).length=BLSSingleCapacity.n P := CurvePoint.point_len ..
  have innerH : (BLSAggregatePublic.enc P code a b pk x Q s.2).length ≤ inner P Q L g := by
    simp only [BLSAggregatePublic.enc,BLSAggregateSetup.state,BLSQuotaRefinement.quota,encodeTuple_cons,encodeTuple_nil,
      List.length_append,List.length_replicate,List.length_nil,length_frame,ha,hb,inner,BLSSingleCapacity.k,hk]
    omega
  refine ⟨innerH,?_⟩
  simp only [E,BLSFuelMachine.envelope,PRFMAC.length_two,List.length_replicate,cap];omega

theorem local_law (K : Subgroup P) (R : Message code) (pop : Bool) (Q t L g : ℕ)
    (pk : Key P) (a b : Scalar P) (x : Word) (q : Fin (ops pop+1) × Word) (s : ℕ × BLSAggregatePublic.S (I:=I) P)
    (len : ∀ i,(code i).length≤L) (hx : x.length≤read P) (hq : q.2.length≤g+1) (hs : inv P g s) :
    (physical P code K R pop Q t L g q.1).run (encodeTuple [q.2,E P code a b pk x Q s]) =
      (O P code pop Q t pk a b x q s).map (fun z => encodeTuple [z.1,E P code a b pk x Q z.2]) := by
  obtain ⟨hin,hout⟩ := fits P code Q L g a b pk x s len hx hs
  obtain ⟨o,w⟩ := q
  have h : (encodeTuple [w,E P code a b pk x Q s]).length≤packet P Q L g := by
    simp only [PRFMAC.length_two,packet];dsimp only at hq;omega
  refine Fin.lastCases ?_ (fun j => ?_) o
  · simp only [physical,Fin.lastCases_last,O,PMF.pure_map]
    exact BLSAggregateAccess.fetch_run _ _ _ _ _ _ _ _ _ h
  · simp only [physical,Fin.lastCases_castSucc,O]
    obtain ⟨fuel,st⟩ := s
    apply (BLSFuelMachine.run _ _ (BLSAggregatePublic.enc P code a b pk x Q) fuel st w
      (BLSAggregatePublic.oracle P code pop Q t pk a b (j,w) st) h ?_).trans
    · cases fuel <;> simp [guarded,BLSFuel.port,BLSFuel.guard,E,PMF.map_comp,Function.comp_def]
    · intro _
      have hn : st.2.length<count g+1 := by obtain ⟨_,h⟩ := hs;dsimp only at h;omega
      exact BLSAggregatePublic.run P code K R pop Q t L (count g+1) _ pk a b w x st j len hn (by
        simp only [PRFMAC.length_two,packet,cap];dsimp only at hin hq;omega)
theorem stable (pop : Bool) (Q t g : ℕ) (pk : Key P) (a b : Scalar P) (x : Word)
    (q : Fin (ops pop+1) × Word) (s : ℕ × BLSAggregatePublic.S (I:=I) P) (hs : inv P g s) (z)
    (hz : z∈(O P code pop Q t pk a b x q s).support) : inv P g z.2 := by
  obtain ⟨o,w⟩ := q
  revert hz
  refine Fin.lastCases ?_ (fun j => ?_) o
  · simp only [O,Fin.lastCases_last,PMF.mem_support_pure_iff]
    rintro rfl;exact hs
  · simp only [O,Fin.lastCases_castSucc,guarded,BLSFuel.port,BLSFuel.guard]
    cases s with
    | mk fuel st =>
      cases fuel with
      | zero => simp only [show ¬1≤0 from by decide,ite_false,PMF.mem_support_pure_iff]; rintro rfl;exact hs
      | succ f =>
        simp only [show 1≤f+1 from by omega,ite_true,PMF.mem_support_map_iff,Nat.add_one_sub_one]
        rintro ⟨y,hy,rfl⟩
        have ht := BLSAggregatePublicSpace.port P code pop Q t pk a b (j,w) st y hy
        obtain ⟨hg,hn⟩ := hs
        constructor <;> dsimp only at * <;> omega
end Foundations.BLSAggregateHost
