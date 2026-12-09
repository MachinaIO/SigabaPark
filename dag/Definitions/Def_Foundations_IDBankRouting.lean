import Definitions.Def_Foundations_IDReplayBank
import Definitions.Def_Foundations_Cascade_PacketRoute
import Definitions.Def_Foundations_MerkleTree_LoopSize
/-! # Variable bank and source input for a bounded replay call
The hidden fetch returns the source input. Between challenge requests the
state keeps the source word, unused challenges, and the first r commitments. -/
namespace Foundations.IDBankRouting
open SigabaNeo Cslib ShamirRoot Cascade.PacketRoute Yao.PrepWriter GlueP ElGamalM GGMHM
open IDNamedFork (C W)
open IDChallengeBankTape (history answers)
abbrev S (h : ℕ) := W × List (C h) × List W
def enc {h : ℕ} (s : S h) := encodeTuple [s.1,answers s.2.1,history s.2.2]
def next {h : ℕ} (q : W) (s : S h) : W × S h :=
  (List.ofFn (s.2.1.headD (fun _ => false)),s.1,s.2.1.tail,if s.2.1.isEmpty then s.2.2 else s.2.2++[q])
noncomputable def joint {h : ℕ} (q : Fin 2 × W) (s : S h) : PMF (W × S h) :=
  PMF.pure (if q.1=1 then (s.1,s) else next q.2 s)
def Inv {h : ℕ} (U V r : ℕ) (s : S h) : Prop :=
  s.1.length≤U ∧ s.2.1.length+s.2.2.length≤r ∧ ∀ w∈s.2.2,w.length≤V
def cap (U V r h : ℕ) := 200*(U+V+r*(2*h+2*V+2)+h+2)
private theorem persist {h U V r : ℕ} (s : S h) (hs : Inv U V r s) (q : W) (hq : q.length≤V) :
    Inv U V r (next q s).2 := by
  obtain ⟨x,xs,l⟩ := s
  rcases hs with ⟨hx,hn,hl⟩
  cases xs with
  | nil => exact ⟨hx,hn,hl⟩
  | cons c tail =>
    refine ⟨hx,?_,?_⟩
    · simp only [List.length_cons] at hn
      change tail.length+(l++[q]).length≤r
      simp;omega
    · intro w hw
      change w∈l++[q] at hw
      simp only [List.mem_append,List.mem_singleton] at hw
      rcases hw with a|rfl
      · exact hl w a
      · exact hq
theorem inv {h U V r : ℕ} (s : S h) (hs : Inv U V r s) (o : Fin 2) (q : W) (hq : q.length≤V)
    (z : W × S h) (hz : z∈(joint (o,q) s).support) : Inv U V r z.2 ∧ z.1.length≤U+h := by
  rw [joint,PMF.mem_support_pure_iff] at hz
  subst z
  split
  · exact ⟨hs,hs.1.trans (Nat.le_add_right ..)⟩
  · exact ⟨persist s hs q hq,by simp [next]⟩
private theorem lengths {h U V r : ℕ} (s : S h) (hs : Inv U V r s) :
    (answers s.2.1).length≤r*(2*h+1) ∧ (history s.2.2).length≤r*(2*V+1) := by
  rcases hs with ⟨_,hn,hl⟩
  constructor
  · rw [answers,Glue.length_encodeTuple_eq _ h (by simp),List.length_map]
    gcongr;omega
  · unfold history
    apply (MerkleTree.MTL.length_encodeTuple_le _ _ hl).trans
    gcongr;omega
noncomputable def expand (L : ℕ) := route L [1,2] (cat (tuple [field L 1]) (field L 2))
noncomputable def fetch (L : ℕ) := route L [1,2,3,4]
  (tuple [field L 2,tuple [field L 2,field L 3,field L 4]])
noncomputable def prep (L : ℕ) := route L [1,2,3,4]
  (tuple [tuple [field L 1,field L 3,field L 4],field L 2,field L 3,field L 4])
noncomputable def merge (L : ℕ) := route L [1,2,3,4]
  (cat (field L 1) (tuple [field L 2,field L 3,field L 4]))
noncomputable def pack (L : ℕ) := route L [1,2,3,4,5,6]
  (tuple [field L 1,tuple [field L 4,field L 2,blank 5 (field L 6) (field L 3)]])
noncomputable def leaf (L h : ℕ) := (⟨IDChallengeBankTape.machine L h,_,le_rfl⟩ : Stage)
noncomputable def localStage (L h : ℕ) (o : Fin 2) := seq (expand L)
  (if o=1 then fetch L else seq (prep L) (seq (first L (leaf L h)) (seq (merge L) (pack L))))
open SigabaNeo.Tape.Prog
private theorem histlen (l : List W) (q : W) :
    (history (l++[q])).length=(history l).length+2*q.length+1 := by
  induction l with
  | nil => simp [history,GGM.length_encodeTuple']
  | cons a l ih => simpa [history,encodeTuple_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using congrArg ((Turing.MultiTapeTM.frame a).length+·) ih
theorem enc_le {U V r h : ℕ} (s : S h) (hs : Inv U V r s) : (enc s).length≤cap U V r h := by
  obtain ⟨a,b⟩ := lengths s hs
  have c := hs.1
  simp [enc,GGM.length_encodeTuple',cap,Nat.mul_add] at *
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
theorem local_run {U V r h : ℕ} (s : S h) (hs : Inv U V r s) (o : Fin 2) (q : W) (hq : q.length≤V) :
    let L := cap U V r h
    ((localStage L h o).M).run (encodeTuple [q,enc s])=
      (joint (o,q) s).map (fun z => encodeTuple [z.1,enc z.2]) := by
  let L := cap U V r h
  obtain ⟨x,xs,l⟩ := s
  obtain ⟨hr,hl⟩ := lengths _ hs
  dsimp only at hr hl
  have hx := hs.1
  dsimp only at hx
  let a := List.ofFn (xs.headD (fun _ => false))
  let rem := answers xs.tail
  let lg := history (l++[q])
  have hrem : rem.length≤(answers xs).length := by
    cases xs <;> simp [rem,answers,encodeTuple_cons]
  have ha : a.length=h := by simp [a]
  have hl' : lg.length=(history l).length+2*q.length+1 := histlen .. 
  have queryBound : (q).length≤L := (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)
  have inputBound : (x).length≤L := (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)
  have answersBound : (answers xs).length≤L := (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)
  have logBound : (history l).length≤L := (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)
  have stateBound : (enc (x,xs,l)).length≤L := (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)
  have answerBound : (a).length≤L := (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)
  have remainingBound : (rem).length≤L := (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)
  have nextLogBound : (lg).length≤L := (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)
  have resultBound : (encodeTuple [a,rem,lg]).length≤L := (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)
  have e : (expand L).M.run (encodeTuple [q,enc (x,xs,l)])=PMF.pure (encodeTuple [q,x,answers xs,history l]) := by
    unfold expand
    rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)]
    simp [value_tuple,cat,blank,field,slice,env,port,ld,updApp,List.take_of_length_le, * ,enc,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    all_goals
      simp only [enc,encodeTuple_cons,encodeTuple_nil,List.append_nil,List.append_assoc] at stateBound resultBound
      simp only [List.take_of_length_le stateBound,List.take_of_length_le resultBound,List.take_of_length_le answerBound,List.take_of_length_le nextLogBound,List.append_assoc]
  have f : (fetch L).M.run (encodeTuple [q,x,answers xs,history l])=PMF.pure (encodeTuple [x,enc (x,xs,l)]) := by
    unfold fetch
    rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)]
    simp [value_tuple,cat,blank,field,slice,env,port,ld,updApp,List.take_of_length_le, * ,enc,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    all_goals
      simp only [enc,encodeTuple_cons,encodeTuple_nil,List.append_nil,List.append_assoc] at stateBound resultBound
      simp only [List.take_of_length_le stateBound,List.take_of_length_le resultBound,List.take_of_length_le answerBound,List.take_of_length_le nextLogBound,List.append_assoc]
  have p : (prep L).M.run (encodeTuple [q,x,answers xs,history l])=PMF.pure (encodeTuple [encodeTuple [q,answers xs,history l],x,answers xs,history l]) := by
    unfold prep
    rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)]
    simp [value_tuple,cat,blank,field,slice,env,port,ld,updApp,List.take_of_length_le, * ,enc,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    all_goals
      simp only [enc,encodeTuple_cons,encodeTuple_nil,List.append_nil,List.append_assoc] at stateBound resultBound
      simp only [List.take_of_length_le stateBound,List.take_of_length_le resultBound,List.take_of_length_le answerBound,List.take_of_length_le nextLogBound,List.append_assoc]
  have m : (merge L).M.run (encodeTuple [encodeTuple [a,rem,lg],x,answers xs,history l])=PMF.pure (encodeTuple [a,rem,lg,x,answers xs,history l]) := by
    unfold merge
    rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)]
    simp [value_tuple,cat,blank,field,slice,env,port,ld,updApp,List.take_of_length_le, * ,enc,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    all_goals
      simp only [enc,encodeTuple_cons,encodeTuple_nil,List.append_nil,List.append_assoc] at stateBound resultBound
      simp only [List.take_of_length_le stateBound,List.take_of_length_le resultBound,List.take_of_length_le answerBound,List.take_of_length_le nextLogBound,List.append_assoc]
  have z : (pack L).M.run (encodeTuple [a,rem,lg,x,answers xs,history l])=PMF.pure (encodeTuple [a,encodeTuple [x,rem,if answers xs=[] then history l else lg]]) := by
    unfold pack
    rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl (by simp [L,cap,enc,GGM.length_encodeTuple',Nat.mul_add] at *;omega)]
    simp [value_tuple,cat,blank,field,slice,env,port,ld,updApp,List.take_of_length_le, * ,enc,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    all_goals
      simp only [enc,encodeTuple_cons,encodeTuple_nil,List.append_nil,List.append_assoc] at stateBound resultBound
      simp only [List.take_of_length_le stateBound,List.take_of_length_le resultBound,List.take_of_length_le answerBound,List.take_of_length_le nextLogBound,List.append_assoc]
  have eq : (answers xs=[]) ↔ xs.isEmpty=true := by cases xs <;> simp [answers,encodeTuple_cons,encodeTuple_nil,Turing.MultiTapeTM.frame]
  have k := IDChallengeBankTape.law L h q xs l (by simp [L,cap,GGM.length_encodeTuple',Nat.mul_add] at *;omega) (by simp [L,cap,GGM.length_encodeTuple',Nat.mul_add] at *;omega) (by simp [L,cap,GGM.length_encodeTuple',Nat.mul_add] at *;omega) (by simp [L,cap,GGM.length_encodeTuple',Nat.mul_add] at *;omega)
  have b := carried L (leaf L h) _ _ [x,answers xs,history l] (by simp [L,cap,GGM.length_encodeTuple',Nat.mul_add] at *;omega) k
  change ((localStage L h o).M).run _=_
  rw [localStage,followed _ _ _ _ e,joint,PMF.pure_map]
  by_cases ho : o=1
  · simpa [ho] using f
  · rw [if_neg ho,followed _ _ _ _ p,followed _ _ _ _ b,followed _ _ _ _ m,z]
    simp [ho,next,enc,a,rem,lg,history,eq,apply_ite]
end Foundations.IDBankRouting
