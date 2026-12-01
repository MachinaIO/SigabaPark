import Definitions.Def_Foundations_IDNominationOrder
/-! # Nomination names the first successful slot and its first chronological match -/
namespace Foundations.IDNamedOutput
open SigabaNeo Cslib IDHostCircuit IDNormalSlot IDResumeRegisters IDChronologicalNomination
open IDNominationOrder (winning)
def pick {r h : ℕ} (keep : W → W) (s : IDSessionResume.State r h) : W := Id.run do
  let some i := IDRepeatedHost.winner (IDNormalHost.project keep s.1.1).2 | return []
  let some (t,c,z) := IDNominate.response (s.1.1.2 i) | return []
  let xs := s.2.map entry
  let k := entry (t,c)
  if k∈xs then return encodeTuple [unary (xs.idxOf k),z] else return []
private theorem nonempty (w : W) (l : List W) : encodeTuple (w::l)≠[] := by simp [SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame]
private theorem yes {h : ℕ} (keep : W → W) (b : Bool) (s : Slot h) :
    winning (IDRequestRoute.slot s)=(view keep b s).won := by
  cases s with
  | unused => simp [winning,IDRequestRoute.slot,nth,Turing.MultiTapeTM.unframe,Turing.MultiTapeTM.dropFrame,view]
  | pending t c => simp [winning,IDRequestRoute.slot,nth_tuple,List.getD,view,IDDirectBridge.after]
  | closed t c z => cases z <;> simp [winning,IDRequestRoute.slot,nth_tuple,List.getD,view,IDDirectBridge.after,
      nonempty]
theorem exact_output {r h : ℕ} (keep : W → W) (s : IDSessionResume.State r h) (len : s.2.length≤r) :
    value (word s) r=pick keep s := by
  let ss := s.1.1.2
  let rows := List.ofFn fun i => IDRequestRoute.slot (ss i)
  let hist := s.2.map entry
  have row : result false (bank ss) [] r=(IDRepeatedHost.winner (IDNormalHost.project keep s.1.1).2).elim [] (fun i => IDRequestRoute.slot (ss i)) := by
    rw [bank,IDNominationOrder.order _ _ _ _ (by simp),IDNominationOrder.slot]
    rw [List.ofFn_eq_map, List.find?_map]
    change Option.getD (Option.map _ (List.find? _ _)) []=_
    have pred : (winning ∘ fun i => IDRequestRoute.slot (ss i))=(fun i => ((IDNormalHost.project keep s.1.1).2 i).won) := by
      funext i;exact yes .. 
    rw [pred]
    unfold IDRepeatedHost.winner
    cases (List.finRange r).find? (fun i => ((IDNormalHost.project keep s.1.1).2 i).won) <;> rfl
  have ix (k : W) : result true (encodeTuple hist) k r =
      if k∈hist then encodeTuple [unary (hist.idxOf k)] else [] := by
    rw [IDNominationOrder.order _ _ _ _ (by simpa [hist] using len)]
    simpa [unary] using IDNominationOrder.index k 0 hist
  have b : nth 1 (word s)=bank ss := by simp [word,nth_tuple,List.getD,ss]
  have l : nth 3 (word s)=encodeTuple hist := by simp [word,nth_tuple,List.getD,hist]
  simp only [value,b,l,row,ix]
  cases e : IDRepeatedHost.winner (IDNormalHost.project keep s.1.1).2 with
  | none => simp [pick,e]
  | some i =>
    have good := List.find?_some (p:=fun j => ((IDNormalHost.project keep s.1.1).2 j).won) e
    have v := yes keep s.1.1.1 (ss i)
    change (view keep s.1.1.1 (ss i)).won=true at good
    rw [good] at v
    cases st : ss i with
    | unused => simp [st,winning,IDRequestRoute.slot,nth,Turing.MultiTapeTM.unframe,Turing.MultiTapeTM.dropFrame] at v
    | pending t c => simp [st,winning,IDRequestRoute.slot,nth_tuple,List.getD] at v
    | closed t c z =>
      cases z with
      | none => simp [st,winning,IDRequestRoute.slot,nth_tuple,List.getD] at v
      | some z =>
        have st' : s.1.1.2 i=.closed t c (some z) := st
        simp only [Option.elim_some,st,IDRequestRoute.slot,Option.elim_some,nth_tuple,List.getD_cons_zero,
          List.getD_cons_succ,nonempty,ite_false]
        unfold pick
        rw [e]
        simp only [st',IDNominate.response]
        simp only [hist,entry] 
        by_cases mem : encodeTuple [t,List.ofFn c] ∈ s.2.map entry <;>
          simp only [mem,ite_false,ite_true,nonempty,nth_tuple,List.getD_cons_zero,Id.run_pure] <;> rfl
end Foundations.IDNamedOutput
