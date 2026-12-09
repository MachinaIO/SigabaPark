import Definitions.Def_Foundations_BLSAggregatePortRoutes
/-! # Raw signing and message-hash handlers for both aggregate BLS variants -/
namespace Foundations.BLSAggregatePorts
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSAggregateROM BLSAggregateClient BLSRecognition
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain BLSAggregatePortRoutes
open BLSAggregateSetup (state)
abbrev W := List Bool
noncomputable def save (B : ℕ) := chain (flatten B) store
noncomputable def core (P : Certified.Params) (pop hash : Bool) (Q t L N B : ℕ) :=
  carry (callArgs hash B) (BLSAggregateReply.machine P pop hash Q t L N) save

variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
local instance : BEq (Idx P I) := instBEqOfDecidableEq

theorem core_run (pop hash : Bool) (Q t L N B : ℕ) (pk k : Key P) (i : I) (a b : Scalar P)
    (x tok : W) (st : BLSAggregateSample.Dict (I:=I) P) (bound : ∀ i,(code i).length≤L) (hn : st.length<N)
    (h : (normalized k.val (code i) x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)).length≤B) :
    (core P pop hash Q t L N B).M.run (normalized k.val (code i) x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)) =
      (ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (sample P pop k i) st).map (fun z =>
        encodeTuple [BLSTableReply.reply P hash a (if pop || decide (k.val=pk.val) then b else 0) z.1,
          state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) (if hash then tok else tok.drop 1) (BLSAggregateSample.table P code z.2)]) := by
  let F := ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (sample P pop k i) st
  let ans := fun e => BLSTableReply.reply P hash a (if pop || decide (k.val=pk.val) then b else 0) e
  rw [←PMF.bind_pure_comp]
  apply carry_run _ _ _ _ _ _ (callArgs_run hash _ _ _ _ _ _ _ _ _ h) F
    (fun z => encodeTuple [ans z.1,BLSAggregateSample.table P code z.2])
  · intro hl
    exact BLSAggregateReply.run P code pop hash Q t L N _ pk k i a b st bound hn ((field_len _ _ List.mem_cons_self).trans hl)
  · intro z _ hl
    apply pure_chain _ _ _ _ ((flatten_run _ _ _ _ _ _ _ hl).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
    intro hb
    exact store_run _ _ _ _ _ _ _ _ hb

/-- Each gate carries the exact fallback state through admission. -/
noncomputable def gated {pred : W → Prop} (R : Recognizer pred) (gate : ℕ → Stage) (next : ℕ → Stage) (B : ℕ) :=
  chain (gate B) fun C => BLSAdmission.stage R C (next C)

open Classical in
theorem gated_law {pred : W → Prop} (R : Recognizer pred) (gate next : ℕ → Stage) (B : ℕ)
    (arg test no yes : W) (h : (gate B).M.run arg=PMF.pure (encodeTuple [test,no,yes])) :
    (gated R gate next B).M.run arg =
      (if pred test then (next (gate B).bound).M.run yes else PMF.pure no) ∧ yes.length≤(gate B).bound := by
  constructor
  · apply pure_chain _ _ _ _ h
    exact BLSAdmission.law R _ _ test no yes
  · exact (field_len _ yes (by simp)).trans (pure_fits _ _ _ h)

variable (K : Subgroup P) (R : Message code)

noncomputable def budget (pop hash : Bool) (Q t L N B : ℕ) :=
  if hash then core P pop hash Q t L N B else
    gated BLSFuelMachine.nonempty quotaGate (core P pop hash Q t L N) B
noncomputable def message (pop hash : Bool) (Q t L N B : ℕ) :=
  gated R messageGate (budget P pop hash Q t L N) B
noncomputable def checkedKey (Q t L N B : ℕ) := gated K keyGate (message P code R false true Q t L N) B
noncomputable def keyed (Q t L N B : ℕ) := gated (BLSPairFormat.recognizer B) openPair (checkedKey P code K R Q t L N) B
noncomputable def machine (pop hash : Bool) (Q t L N B : ℕ) :=
  chain (BLSQuotaPorts.openState B) fun C =>
    if hash && !pop then keyed P code K R Q t L N C else chain (own C) (message P code R pop hash Q t L N)

noncomputable def serving (pop hash : Bool) (Q t : ℕ) (pk k : Key P) (a b : Scalar P) (m x tok : W)
    (st : BLSAggregateSample.Dict (I:=I) P) : PMF W :=
  let fail := PMF.pure (reject (state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)))
  match decodeBy code m with
  | none => fail
  | some i => if !hash && tok.isEmpty then fail else
    (ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (sample P pop k i) st).map (fun z =>
      encodeTuple [BLSTableReply.reply P hash a (if pop || decide (k.val=pk.val) then b else 0) z.1,
        state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) (if hash then tok else tok.drop 1) (BLSAggregateSample.table P code z.2)])

noncomputable def semantic (pop hash : Bool) (Q t : ℕ) (pk : Key P) (a b : Scalar P) (w x tok : W)
    (st : BLSAggregateSample.Dict (I:=I) P) : PMF W :=
  let fail := PMF.pure (reject (state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)))
  let serve := fun k m => serving P code pop hash Q t pk k a b m x tok st
  if hash && !pop then match decodeArgs 2 w with
    | some [kw,m] => match readKey P kw with | some k => serve k m | none => fail
    | _ => fail
  else serve pk w

theorem message_run (pop hash : Bool) (Q t L N B : ℕ) (pk k : Key P) (a b : Scalar P) (m x tok : W)
    (st : BLSAggregateSample.Dict (I:=I) P) (bound : ∀ i,(code i).length≤L) (hn : st.length<N)
    (h : (normalized k.val m x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)).length≤B) :
    (message P code R pop hash Q t L N B).M.run (normalized k.val m x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)) =
      serving P code pop hash Q t pk k a b m x tok st := by
  classical
  obtain ⟨eq,h₁⟩ := gated_law R messageGate (budget P pop hash Q t L N) B _ _ _ _ (messageGate_run _ _ _ _ _ _ _ _ _ h)
  apply eq.trans
  by_cases hm : ∃ i,code i=m
  · obtain ⟨i,rfl⟩ := hm
    have dec : decodeBy code (code i)=some i := by
      unfold decodeBy
      split
      · rename_i hh;congr 1;exact code.injective (Classical.choose_spec hh)
      · simp_all
    rw [if_pos ⟨i,rfl⟩]
    simp only [serving,dec]
    cases hash
    · obtain ⟨eq₂,h₂⟩ := gated_law BLSFuelMachine.nonempty quotaGate (core P pop false Q t L N) _ _ _ _ _ (quotaGate_run _ _ _ _ _ _ _ _ _ h₁)
      apply eq₂.trans
      by_cases empty : tok=[]
      · simp [empty]
      · simpa [empty] using core_run P code pop false Q t L N _ pk k i a b x tok st bound hn h₂
    · exact core_run P code pop true Q t L N _ pk k i a b x tok st bound hn h₁
  · simp [hm,serving,decodeBy]
theorem run (pop hash : Bool) (Q t L N B : ℕ) (pk : Key P) (a b : Scalar P) (w x tok : W)
    (st : BLSAggregateSample.Dict (I:=I) P) (bound : ∀ i,(code i).length≤L) (hn : st.length<N)
    (h : (encodeTuple [w,state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)]).length≤B) :
    (machine P code K R pop hash Q t L N B).M.run (encodeTuple [w,state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)]) =
      semantic P code pop hash Q t pk a b w x tok st := by
  classical
  apply pure_chain _ _ _ _ ((BLSQuotaPorts.openState_run _ _ _ h).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
  intro h₁
  by_cases keyedMode : hash && !pop
  · obtain ⟨rfl,rfl⟩ : hash=true ∧ pop=false := by simpa using keyedMode
    simp only [Bool.not_false,Bool.and_self,ite_true,semantic]
    obtain ⟨eq,h₂⟩ := gated_law (BLSPairFormat.recognizer _) openPair (checkedKey P code K R Q t L N) _ _ _ _ _
      (openPair_run _ _ _ _ _ _ _ _ h₁)
    apply eq.trans
    by_cases hp : BLSPairFormat.Form (BLSQuotaPorts.openState B).bound w
    · rw [if_pos hp]
      obtain ⟨_,kw,m,rfl⟩ := hp
      rw [EtM.decodeArgs_pair]
      rw [show encodeTuple [kw,m] ++ state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)=
        normalized kw m x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st) from BLSQuotaMachine.append_tuple ..] at h₂ ⊢
      obtain ⟨eq',h₃⟩ := gated_law K keyGate (message P code R false true Q t L N) _ _ _ _ _ (keyGate_run _ _ _ _ _ _ _ _ _ h₂)
      apply eq'.trans
      by_cases hk : kw∈keys P
      · simp only [readKey,hk,ite_true,dif_pos]
        exact message_run P code R false true Q t L N _ pk ⟨kw,hk⟩ a b m x tok st bound hn h₃
      · simp [readKey,hk]
    · rw [if_neg hp]
      have bad : decodeArgs 2 w=none := by
        cases hd : decodeArgs 2 w with
        | none => rfl
        | some l =>
          obtain ⟨len,eq⟩ := EtM.decodeArgs_some hd
          rcases l with _|⟨k,_|⟨m,_|⟨j,js⟩⟩⟩ <;> simp at len
          exact False.elim (hp ⟨(field_len _ w List.mem_cons_self).trans h₁,k,m,eq.symm⟩)
      simp [bad]
  · simp only [semantic,keyedMode,ite_false]
    apply pure_chain _ _ _ _ (own_run _ _ _ _ _ _ _ _ h₁)
    exact message_run P code R pop hash Q t L N _ pk pk a b w x tok st bound hn

end Foundations.BLSAggregatePorts
