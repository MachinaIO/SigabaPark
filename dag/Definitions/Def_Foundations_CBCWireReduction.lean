import Definitions.Def_Foundations_CBCWireCodec
import Definitions.Def_Foundations_CBCEncodedSecurity

/-! # Native block-oracle compiler for the complete variable-length CBC domain
The front end rejects the empty word as well as malformed block lengths. All
positive block counts up to the cap use the same underlying block function. -/
namespace Foundations.CBCWireReduction
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Crypto Turing GlueP GGMHM
open EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCWireCodec (codec)
def code (n L : ℕ) (q : W) := if q=[] then List.replicate (n*L+1) false else q
def gate (n L : ℕ) : Prog 42 :=
  .ifBlank 0 (putW 41 (List.replicate (n*L+1) false)) (.prim (.copy 41 0))
noncomputable def machine (n L T : ℕ) := boundedM (gate n L) T
theorem gate_law (n L T : ℕ) (q : W) (hq : q.length≤T) : (machine n L T).run q=PMF.pure (code n L q) := by
  have cf : (gate n L).CoinFree := by
    have h := coinFree_putW (41:Fin 42) (List.replicate (n*L+1) false)
    simpa [gate,CoinFree,coinFreeB] using h
  have lf : (gate n L).LoopFree := ⟨loopFree_putW ..,trivial⟩
  rw [machine,run_boundedM _ lf cf,gate,Tape.Prog.run_ifBlank]
  by_cases h : q=[] <;> simp [inputStore,List.take_of_length_le (hq.trans (Nat.le_succ _)),code,h,run_putW,run_prim,Prim.apply]

noncomputable def compiled (n L : ℕ) (A : Machine 1) (x : W) :=
  CBCVariableReduction.reduction n L x (KeyedMachineRelay.reduction (machine n L A.time) A (max A.time (n*L+1)) n)
noncomputable def factor (n L : ℕ) (A : Machine 1) (x : W) :=
  CBCVariableReduction.factor n L x * KeyedMachineRelay.overhead (machine n L A.time) A.time (max A.time (n*L+1)) n

theorem cost (n L : ℕ) (A : Machine 1) (x : W) : (compiled n L A x).cost≤factor n L A x*A.cost := by
  unfold factor
  rw [Nat.mul_assoc]
  exact (CBCVariableReduction.cost ..).trans (Nat.mul_le_mul_left _ (InlineFwd.cost_fwdMachine_le _ ..))

noncomputable def outer {n L : ℕ} (hn : 0<n) (f : CBCInput n L → Block n) :=
  (codec n L hn).wordOracle (fun z => (StateT.lift (PMF.pure (f z)) : StateT Unit PMF _))

theorem observe {n L : ℕ} (hn : 0<n) (g : Block n → Block n) (q : Fin 1 × W) (u : Unit) :
    CBCVariableReduction.outer n L hn (CBCFixedInputs.raw g) (0,code n L q.2) u=outer (L:=L) hn (cbcMacFinite g) q u := by
  classical
  let c := codec n L hn
  change PMF.pure (CBCVariableLaw.answer n L hn (CBCFixedInputs.raw g) (code n L q.2),u)=_
  by_cases good : ∃ a : CBCInput n L,CBCEncodedInputs.wire a=q.2
  · obtain ⟨a,h⟩ := good
    have eq : c.decodeQuery q=some a := (c.decodeQuery_eq_some_iff q a).mpr (Prod.ext (Subsingleton.elim _ _) h)
    have ne := ((CBCWireCodec.exists_wire hn _).mp ⟨a,h⟩).1
    change _=c.wordOracle (fun z => (StateT.lift (PMF.pure (cbcMacFinite g z)) : StateT Unit PMF _)) q u
    rw [code,if_neg ne,←h,CBCEncodedInputs.answer]
    simp only [OracleCodec.wordOracle,eq]
    change PMF.pure (_,u)=(PRF.funWord <$> (StateT.lift (PMF.pure (cbcMacFinite g a)) : StateT Unit PMF _)) u
    simp [StateT.lift,Functor.map,StateT.map] <;> rfl
  · have eq : c.decodeQuery q=none := by
      cases he : c.decodeQuery q with
      | none => rfl
      | some a => exact (good ⟨a,congrArg Prod.snd ((c.decodeQuery_eq_some_iff q a).mp he)⟩).elim
    change _=c.wordOracle (fun z => (StateT.lift (PMF.pure (cbcMacFinite g z)) : StateT Unit PMF _)) q u
    simp only [OracleCodec.wordOracle,eq]
    by_cases empty : q.2=[]
    · simp [code,empty,CBCVariableLaw.answer,CBCVariableGate.admits,StateT.pure] <;> rfl
    · have deny : ¬CBCVariableGate.admits n L q.2.length := fun h => good ((CBCWireCodec.exists_wire hn _).mpr ⟨empty,h⟩)
      simp [code,empty,CBCVariableLaw.answer,deny,StateT.pure] <;> rfl

theorem law {n L : ℕ} (hn : 0<n) (A : Machine 1) (x y : W) (g : Block n → Block n) :
    (compiled n L A x).runWith (PRF.evalOracle n (PRF.applyFun g)) y () =
      A.runWith (outer (L:=L) hn (cbcMacFinite g)) x () := by
  let O := CBCVariableReduction.outer n L hn (CBCFixedInputs.raw g)
  let R := outer (L:=L) hn (cbcMacFinite g)
  have len (q : W) (u : Unit) (z : W × Unit) (hz : z ∈ (O (0,code n L q) u).support) : z.1.length≤n := by
    change z ∈ (PMF.pure (_,u)).support at hz
    simp only [PMF.mem_support_pure_iff] at hz
    subst z
    unfold CBCVariableLaw.answer
    split
    · next h =>
      obtain ⟨_,hw,_⟩ := ANSIRawMachine.chunks n hn _ h.2
      exact (BlockTagStages.digest_width n (CBCFixedInputs.raw g) (fun _ _ => PRF.funWord_length _) (List.replicate n false) (by simp) _ hw).le
    · simp
  change (CBCVariableReduction.reduction n L x _).runWith (PRF.evalOracle n (fun z => PMF.pure (CBCFixedInputs.raw g z))) y ()=A.runWith R x ()
  rw [CBCVariableReduction.law n L hn (CBCFixedInputs.raw g) (fun _ _ => PRF.funWord_length _) x]
  rw [(KeyedMachineRelay.law _ (code n L) A (max A.time (n*L+1)) n (gate_law n L A.time) (fun q h => by
    unfold code;split <;> simp_all) O len x ()).2]
  have st := Relay.runWith_stateMap R (EncodedPRFForward.joined O (code n L)) (fun u => ((),u))
    (fun q u => by simp only [EncodedPRFForward.joined,show O (0,code n L q.2) u=R q u from observe hn g q u])
    (A.machine.runOracle A.time x) ()
  unfold Machine.runWith
  rw [st,PMF.map_comp]
  exact PMF.map_id _
end Foundations.CBCWireReduction
