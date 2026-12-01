import Definitions.Def_Foundations_SealedTagTrialReply
import Definitions.Def_Foundations_SealedTagTrialCap
import Definitions.Def_Foundations_OneAssociatedPrivacyExchange

/-! Run both halves of an encryption transaction around one physical call to the signing host. -/
namespace Foundations.SealedTagTrialExchange
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace
open SealedTagOneSignature (W History)
open SealedTagAppendTape (state)
def span (T R S v n t : ℕ) := 32*(T+R+S+v+n+t+1)
def scale (p : MAC.Params) (T R S v n t : ℕ) := span T R S v n t + 32*SealedTagSigningGate.dummyLen p
noncomputable def prepare (p : MAC.Params) (B H j : ℕ) :=
  (SealedTagTrialCap.machine p B H).andThenLin (SealedTagTrialRequest.machine p B j)
noncomputable def handler (p : MAC.Params) (M : Machine) (T R S v n t H j : ℕ)
    (hp : (prepare p (scale p T R S v n t) H j).tapes≤M.tapes)
    (hs : (SealedTagTrialReply.machine (scale p T R S v n t) v n t).tapes≤M.tapes) :=
  let B := scale p T R S v n t
  let P := prepare p B H j
  let N := SealedTagTrialReply.machine B v n t
  let C := carrier (256*(B+1))
  ExchangeRoutine.routine C (ops:=1) 0 M P N hp hs T R (4*nn C+4+P.cost+N.cost) false
noncomputable def result (p : MAC.Params) (v n t j R : ℕ) (m : W) (rs : History) (a : W) :=
  let keep := decide (rs.length=j)
  SealedTagTrialReply.outcome v n keep (decide (MAC.IsMsg p m)) m
    (if keep then a.take R else SealedTagTrialReply.zeroTag t) rs
theorem transaction {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : MAC.Params) (M : Machine) (T R S v n t H j : ℕ)
    (hp hs) (m : W) (rs : History) (hm : m.length≤T) (hst : (state rs).length≤S) :
    Relay.FwdRuns O (handler p M T R S v n t H j hp hs) (Inline.layout m [] (state rs))
      (fun u => (O (0,SealedTagTrialRequest.request p j (SealedTagTrialCap.message p H m rs) rs) u).bind fun z =>
        (result p v n t j R (SealedTagTrialCap.message p H m rs) rs z.1).map fun r => (Inline.layout m r.1 (state r.2),z.2)) := by
  let B := scale p T R S v n t
  let P := prepare p B H j
  let N := SealedTagTrialReply.machine B v n t
  let C := carrier (256*(B+1))
  let K := 4*nn C+4+P.cost+N.cost
  let raw := SealedTagTrialCap.message p H m rs
  let keep := decide (rs.length=j)
  let yes := decide (MAC.IsMsg p raw)
  let out := fun a : W => (result p v n t j R raw rs a).map (fun z => (z.1,state z.2))
  have wid := width_eq (256*(B+1))
  change nn C=nn (carrier 0)+4096*(256*(B+1)) at wid
  have dims : T+R+S+v+n+t+1≤B ∧ SealedTagSigningGate.dummyLen p≤B ∧
      4*v+4*(max T (SealedTagSigningGate.dummyLen p)+max R t)+2*n+5≤B := by dsimp [B,scale,span];omega
  have rawLen : raw.length≤ max T (SealedTagSigningGate.dummyLen p) := by
    unfold raw SealedTagTrialCap.message
    split
    · simpa [SealedTagSigningGate.dummy] using Nat.le_max_right T (SealedTagSigningGate.dummyLen p)
    · exact hm.trans (Nat.le_max_left ..)
  have cap : CommitQuery.limit C R=R := Nat.min_eq_left (by omega)
  have clip : m.take (T+1)=m := List.take_of_length_le (by omega)
  have flag : (EtMM.flagW yes).length≤1 := by cases yes <;> decide
  have sz : (SealedTagTrialRequest.saved p j raw rs).length<nn C := by
    change (encodeTuple [raw,[keep],EtMM.flagW yes,state rs]).length<nn C
    simp [GGM.length_encodeTuple'];omega
  have h := NonceRouteExchange.step C O 0 M P N hp hs T R K m (state rs)
    (SealedTagTrialRequest.request p j raw rs) (SealedTagTrialRequest.saved p j raw rs) (by omega) (by omega)
    (by dsimp [K];omega) (by have h := Machine.time_le_cost P;dsimp [K];omega)
    (by have h := Machine.time_le_cost N;dsimp [K];omega) (by
      simp [LocalRoutine.input,clip,GGM.length_encodeTuple',K];omega) (by
      simp only [P,prepare,LocalRoutine.input,clip,Bool.false_eq_true,ite_false,Machine.run_andThenLin,SealedTagTrialCap.capped p B H m rs (by omega) (by omega) dims.2.1,PMF.pure_bind]
      exact SealedTagTrialRequest.law p B j raw rs (by omega) (by omega) dims.2.1)
    (by unfold SealedTagTrialRequest.request
        split
        · omega
        · change (List.replicate (SealedTagSigningGate.dummyLen p) false).length<nn C
          rw [List.length_replicate];omega) sz out (by
      intro a
      have bound := List.length_take_le R a
      simpa only [N,SealedTagTrialRequest.saved,←encodeTuple_cons,cap,out,result,PMF.map_comp,Function.comp_def]
        using SealedTagTrialReply.law B v n t keep yes raw (a.take R) rs (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)) (by
      intro a z hz
      obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      change r∈(SealedTagTrialReply.outcome v n keep yes raw _ rs).support at hr
      unfold SealedTagTrialReply.outcome at hr
      split at hr
      · obtain ⟨iv,hi,h⟩ := (PMF.mem_support_bind_iff ..).mp hr
        obtain ⟨pad,hp,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
        have i := BitString.length_of_mem_support_uniformList hi
        have n' := BitString.length_of_mem_support_uniformList hp
        have clipLen := List.length_take_le R a
        have st := hst
        simp only [state,GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at st
        by_cases hj : rs.length=j <;> simp [keep,hj,SealedTagOneSignature.wire,SealedTagOneSignature.record,SealedTagRecordTape.privateWord,
          state,SealedTagAppendTape.tally,SealedTagAppendTape.publicLog,SealedTagHistorySearch.packed,
          encodeTuple_cons,encodeTuple_nil,length_frame,i,n',SealedTagTrialReply.zeroTag] at st ⊢ <;> omega
      · rw [PMF.mem_support_pure_iff] at hr;subst r;simp;omega)
  simpa only [out,handler,B,P,N,C,K,raw,PMF.map_comp,Function.comp_def] using h
end Foundations.SealedTagTrialExchange
