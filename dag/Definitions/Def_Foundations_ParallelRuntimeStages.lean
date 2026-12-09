import Definitions.Def_Foundations_ParallelMaskDraw
import Definitions.Def_Foundations_GuardedPrefixPacket

/-! Runtime PMAC message scanning and accumulation on binary registers. -/
namespace Foundations.ParallelRuntimeStages
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open PrefixCBCExpansion (Block)
open HashComposeMachineView (W)

def state {n : ℕ} (a : Block n) (xs : List W) :=
  encodeTuple [xs.headD [],[!xs.isEmpty],PRF.funWord a,xs.tail.flatten]

def pop (d C : ℕ) : Prog 42 :=
  .ifBlank 4 (putW 6 [false]) (putW 6 [true]) ⨾ mvL 5 4 d ⨾ frmL 41 C [5,6,3,4]

def advance (d C : ℕ) : Prog 42 :=
  .ifBit 2 (.prim (.carry OTP.xorOp 3 1)) (Prog.nop 1) ⨾ pop d C

theorem pop_flags (d C : ℕ) : (pop d C).LoopFree ∧ (pop d C).CoinFree := by
  refine ⟨⟨⟨loopFree_putW ..,loopFree_putW ..⟩,lf_mvL ..,lf_frmL ..⟩,?_⟩
  have hf := coinFree_putW (6:Fin 42) [false]
  have ht := coinFree_putW (6:Fin 42) [true]
  have hm := cf_mvL (5:Fin 42) 4 d
  have hr := cf_frmL (41:Fin 42) C [5,6,3,4]
  simp only [CoinFree] at *
  simp [pop,coinFreeB,hf,ht,hm,hr]
theorem flags (d C : ℕ) : (advance d C).LoopFree ∧ (advance d C).CoinFree := by
  exact ⟨⟨⟨trivial,trivial⟩,(pop_flags d C).1⟩,SchnorrM.SchnorrImpl.cf_seq rfl (pop_flags d C).2⟩

theorem pop_run {n : ℕ} (d C : ℕ) (hd : 0<d) (a : Block n) (xs : List W) (s : Store 42)
    (ha : s 3=PRF.funWord a) (hx : s 4=xs.flatten) (h5 : s 5=[]) (h6 : s 6=[]) (out : s 41=[])
    (width : ∀ x∈xs,x.length=d) (fit : xs.flatten.length≤C) (hn : n≤C) (pos : 0<C) :
    (pop d C).run s 41=state a xs := by
  have core (flag : Bool) (head tail : W) (eq : s 4=head++tail)
      (hhead : (s 4).take d=head) (htail : (s 4).drop d=tail) :
      (frmL 41 C [5,6,3,4]).run
        ((mvL 5 4 d).run ((putW 6 [flag]).run s)) 41=encodeTuple [head,[flag],PRF.funWord a,tail] := by
    rw [run_putW,run_mvL (by decide : (5:Fin 42)≠4)]
    have hl : head.length+tail.length≤C := by simpa [←List.length_append,←eq,hx] using fit
    rw [run_frmL 41 C [5,6,3,4] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> simp [updApp,h5,h6,ha,hhead,htail,PRF.funWord_length] <;> omega)]
    simp [updApp,h5,h6,ha,hhead,htail,out]
  cases xs with
  | nil =>
    simp only [List.flatten_nil] at hx
    simp only [pop,run_seq,run_ifBlank,hx,ite_true]
    exact core false [] [] (by simpa using hx) (by simp [hx]) (by simp [hx])
  | cons x xs =>
    have len := width x (List.mem_cons_self ..)
    have ne : s 4≠[] := by intro eq;have z := congrArg List.length hx;simp [eq,len] at z;omega
    simp only [pop,run_seq,run_ifBlank,ne,ite_false]
    exact core true x xs.flatten hx (by rw [hx,List.flatten_cons,List.take_left' len]) (by rw [hx,List.flatten_cons,List.drop_left' len])

noncomputable def next (d C : ℕ) := parseM [1,2,3,4] (advance d C) (C+2) (8*C+12)
noncomputable def first {n : ℕ} (d C : ℕ) :=
  boundedM (.prim (.copy 4 0) ⨾ putW 3 (PRF.funWord (0:Block n)) ⨾ pop d C) C
noncomputable def finish (C : ℕ) := parseM [1,2,3,4] (.prim (.copy 41 3)) (C+2) (8*C+12)

theorem initial {n : ℕ} (d C : ℕ) (hd : 0<d) (xs : List W) (width : ∀ x∈xs,x.length=d)
    (fit : xs.flatten.length≤C) (hn : n≤C) (pos : 0<C) :
    (first (n:=n) d C).run xs.flatten=PMF.pure (state (0:Block n) xs) := by
  let P : Prog 42 := .prim (.copy 4 0) ⨾ putW 3 (PRF.funWord (0:Block n)) ⨾ pop d C
  have lf : P.LoopFree := ⟨trivial,loopFree_putW ..,(pop_flags ..).1⟩
  have cf : P.CoinFree := SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (pop_flags ..).2)
  rw [first,run_boundedM P lf cf]
  dsimp only [P]
  apply congrArg PMF.pure
  simp only [run_seq,run_prim,run_putW]
  apply pop_run _ _ hd _ _ _ _ _ _ _ _ width fit hn pos <;> simp [Prim.apply,inputStore,updApp,List.take_of_length_le fit]
  simpa using fit.trans (Nat.le_succ C)

theorem last {n : ℕ} (C : ℕ) (a : Block n) (hn : n≤C) :
    (finish C).run (state a [])=PMF.pure (PRF.funWord a) := by
  rw [state,finish,run_parseM [1,2,3,4] (by unfold Reserved;decide) (.prim (.copy 41 3)) trivial rfl _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> simp [PRF.funWord_length] <;> omega)
    (by simp [GGM.length_encodeTuple',PRF.funWord_length];omega)]
  simp [run_prim,Prim.apply,ld,updApp]

end Foundations.ParallelRuntimeStages
