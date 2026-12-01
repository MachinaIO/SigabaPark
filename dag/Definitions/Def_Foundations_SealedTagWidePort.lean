import Definitions.Def_Foundations_SealedTagCounterRows
import Definitions.Def_Foundations_ParallelInnerRuntime
import Definitions.Def_Foundations_GaloisIVLookup

/-! Compile a wide-pad oracle into a sequence of word PRF calls at IV/counter addresses. -/
namespace Foundations.SealedTagWidePort
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM
abbrev W := List Bool
def program (v : ℕ) : List W → Prog 42
  | [] => nop 41
  | c::cs => .prim (.copy 3 0) ⨾ mvL 41 3 v ⨾ NumberKit.emitW 41 c ⨾ program v cs
def packed (v : ℕ) (cs : List W) (q : W) := cs.flatMap (fun c => q.take v ++ c)
theorem eval (v : ℕ) (cs : List W) (s : Store 42) :
    (program v cs).run s 41=s 41++packed v cs (s 0) := by
  induction cs generalizing s with
  | nil => simp [program,run_nop,packed]
  | cons c cs ih =>
    simp [program,run_seq,ih,NumberKit.run_emitW,run_mvL (by decide : (41:Fin 42)≠3),
      run_prim,Prim.apply,packed,List.append_assoc]
theorem shape (v : ℕ) (cs : List W) : (program v cs).LoopFree ∧ (program v cs).CoinFree := by
  induction cs with
  | nil => exact ⟨trivial,rfl⟩
  | cons c cs ih =>
    exact ⟨⟨trivial,lf_mvL ..,DHM.lf_emitW ..,ih.1⟩, by
      simpa [program,CoinFree,coinFreeB] using And.intro (cf_mvL (41:Fin 42) 3 v)
        (And.intro (NumberKit.coinFree_emitW (41:Fin 42) c) ih.2)⟩
noncomputable def prep (v : ℕ) (cs : List W) := boundedM (program v cs) v
theorem prepared (v : ℕ) (cs : List W) (q : W) : (prep v cs).run q=PMF.pure (packed v cs q) := by
  rw [prep,run_boundedM _ (shape ..).1 (shape ..).2,eval]
  simp [inputStore,packed,List.take_take]
def counters (d L : ℕ) (hl : L≤2^d) := List.ofFn fun i : Fin L =>
  PRF.funWord ((BitString.equivFin d).symm (Fin.castLE hl i))
def slots (v d L : ℕ) (hl : L≤2^d) :=
  if v+d=0 then List.replicate L [true] else counters d L hl
noncomputable def relay (v d L m : ℕ) (hl : L≤2^d) (A : Machine 1) :=
  let M := prep v (slots v d L hl)
  KeyedMachineRelay.reduction M A M.time (L*m)
noncomputable def machine (v d L m : ℕ) (hl : L≤2^d) (A : Machine 1) :=
  ParallelRuntimeVector.machine (v+d) m L (relay v d L m hl A)
def expanded (v d L m : ℕ) (hl : L≤2^d) (g : W → W) (q : W) :=
  ParallelRuntimeVector.bytes (v+d) m g L (packed v (slots v d L hl) q)
theorem online (v d L m : ℕ) (hl : L≤2^d) (A : Machine 1) (g : W → W) (x : W) :
    (machine v d L m hl A).runWith (ParallelRuntimeVector.host g) x () =
      A.runWith (ParallelRuntimeVector.host (expanded v d L m hl g)) x () := by
  let M := prep v (slots v d L hl)
  let e := packed v (slots v d L hl)
  let O := ParallelRuntimeVector.host (ParallelRuntimeVector.bytes (v+d) m g L)
  have eq (q : W) : M.run q=PMF.pure (e q) := prepared .. 
  have h := KeyedMachineRelay.law M e A M.time (L*m) (fun q _ => eq q)
    (fun q _ => MLoop.length_le_time_of_mem_run M q _ (by rw [eq];simp)) O (by
      intro q u z hz
      rw [show O (0,e q) u=PMF.pure (_,u) from rfl,PMF.mem_support_pure_iff] at hz
      subst z
      exact ParallelRuntimeVector.size ..) x ()
  rw [machine,ParallelRuntimeVector.law]
  apply h.2.trans
  let G := ParallelRuntimeVector.host (expanded v d L m hl g)
  have st := Relay.runWith_stateMap G (EncodedPRFForward.joined O e) (fun u => ((),u))
    (fun q u => by simp [G,O,ParallelRuntimeVector.host,EncodedPRFForward.joined,expanded,e])
    (A.machine.runOracle A.time x) ()
  unfold Machine.runWith
  rw [st,PMF.map_comp]
  exact PMF.map_id _
theorem canonical (v d L m : ℕ) (hl : L≤2^d) (hd : 0<v+d) (iv : BitString v) (f : PRF.Funs (v+d) m) :
    expanded v d L m hl (fun w => PRF.funWord (f (PRF.wordFun (v+d) w))) (PRF.funWord iv)=
      PRF.funWord (SealedTagCounterRows.wide v d L m hl f iv) := by
  let xs := List.ofFn fun i : Fin L => PRF.funWord (SealedTagCounterRows.address v d L hl (iv,i))
  have rep : packed v (slots v d L hl) (PRF.funWord iv)=xs.flatten := by
    rw [packed,slots,if_neg (Nat.ne_of_gt hd),List.take_of_length_le (PRF.funWord_length iv).le]
    simp only [counters,xs,List.flatMap_def,List.map_ofFn,Function.comp_apply]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    exact (List.ofFn_fin_append iv ((BitString.equivFin d).symm (Fin.castLE hl i))).symm
  rw [expanded,rep,ParallelInnerRuntime.packets _ _ _ hd _ xs (by simp [xs]) (by simp [xs,PRF.funWord_length]),
    SealedTagCounterRows.wide,PRFOutputBlocks.flatten_eq]
  simp [xs,List.flatMap_def,List.map_ofFn,Function.comp_def,PRF.funWord_length,PRF.wordFun_funWord,List.take_of_length_le]
theorem allWidths (v d L m : ℕ) (hl : L≤2^d) (iv : BitString v) (f : PRF.Funs (v+d) m) :
    expanded v d L m hl (fun w => PRF.funWord (f (PRF.wordFun (v+d) w))) (PRF.funWord iv)=
      PRF.funWord (SealedTagCounterRows.wide v d L m hl f iv) := by
  by_cases hd : 0<v+d
  · exact canonical v d L m hl hd iv f
  obtain rfl : v=0 := by omega
  obtain rfl : d=0 := by omega
  have lim : L≤1 := by simpa using hl
  rw [SealedTagCounterRows.wide,PRFOutputBlocks.flatten_eq]
  interval_cases L
  · simp [expanded,ParallelRuntimeVector.bytes]
  · have same : PRF.wordFun 0 []=SealedTagCounterRows.address 0 0 1 hl (iv,0) := by
      funext i;exact i.elim0
    simp [expanded,slots,packed,ParallelRuntimeVector.bytes,List.ofFn_succ,same,
      List.take_of_length_le (PRF.funWord_length _).le]
noncomputable def overhead (v d L m : ℕ) (hl : L≤2^d) (A : Machine 1) :=
  let M := prep v (slots v d L hl)
  let H := ParallelRuntimeVector.port (relay v d L m hl A).time (v+d) m L
  InlineFwd.fwdFactor0 (fun _ : Fin 1 => H) H.time (L*m) 0*InlineFwd.wsFactor 0*
    KeyedMachineRelay.overhead M A.time M.time (L*m)
theorem cost (v d L m : ℕ) (hl : L≤2^d) (A : Machine 1) :
    (machine v d L m hl A).cost≤overhead v d L m hl A*A.cost := by
  let M := prep v (slots v d L hl)
  have h : (relay v d L m hl A).cost≤KeyedMachineRelay.overhead M A.time M.time (L*m)*A.cost :=
    InlineFwd.cost_fwdMachine_le ..
  apply (ParallelRuntimeVector.budget _ _ _ _).trans
  exact (Nat.mul_le_mul_left _ h).trans_eq (by unfold overhead;ring)
end Foundations.SealedTagWidePort
