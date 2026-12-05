import Definitions.Def_Foundations_ElGamal_FwdKit
import Definitions.Def_Foundations_BonehBoyenMasterSearch
import Definitions.Def_Foundations_BonehBoyenSecondSearch
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! Feed a native two-frame forgery directly to the raw d-CDH master branch.
The decoder strips the signature field and zero-extends the forged message.
Parsing fuel is bounded by the emitting machine's output clock. -/
namespace Foundations.BonehBoyen.MasterForgery
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing PuncturedPoints
open Cascade.PacketRoute Yao.PrepWriter
def writer (P : CP) (l : ℕ) := cat (field l 1) (lit (List.replicate (CurveField.W P.val.q-l) false))
noncomputable def decoder (P : CP) (B l : ℕ) := route B [1,2] (writer P l)

theorem decode (P : CP) (B l : ℕ) (raw m sig : Word) (parsed : decodeArgs 2 raw=some [m,sig])
    (cap : raw.length≤B) (len : m.length=l) (hl : l≤CurveField.W P.val.q) :
    (decoder P B l).M.run raw=PMF.pure (CurveField.word P.val.q (val m)) := by
  have canonical := ElGamalFK.decodeArgs_eq_some parsed
  subst raw
  rw [decoder,route_run _ _ [m,sig] _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl cap]
  have small : val m<2^l := len ▸ val_lt m
  have h := RandomSigner.pad l (CurveField.W P.val.q) (val m) hl small
  rw [←len,toBits_val] at h
  simpa (config:={decide:=true}) [writer,cat,field,slice,lit,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le len.le,len,AdditivePad.word] using congrArg PMF.pure h

def good (P : CP) (B l a h : ℕ) (raw : Word) :=
  ∃ m sig, decodeArgs 2 raw=some [m,sig] ∧ raw.length≤B ∧ m.length=l ∧ val m=a ∧ a<P.val.q ∧ h<P.val.q
noncomputable def game (P : CP) (B l d : ℕ) := (SearchWrapper.joint P.val).map fun z =>
  (encodeTuple (SearchWrapper.fields P.val d z.1 z.2 false),{w | good P B l z.1 z.2 w})
noncomputable def solver (P : CP) (l d : ℕ) (E : Evaluator P.val) (A : Machine) :=
  MasterSearch.solver P d E (A.andThenLin (decoder P A.time l).M)
noncomputable def factor (P : CP) (B l d : ℕ) (E : Evaluator P.val) :=
  MasterSearch.multiplier P d (MasterMachine.stage P d E).bound*(500000*(decoder P B l).bound)

attribute [local irreducible] decoder
theorem gain (P : CP) (l d : ℕ) (hl : l≤CurveField.W P.val.q) (ds : List ℕ) (E : Evaluator P.val) (A : Machine) :
    A.solveProb (game P A.time l d) ≤ (dCDH.problem ⟨P.val,d,ds⟩).gain (solver P l d E A) := by
  apply LE.le.trans _ (MasterSearch.gain P d ds E (A.andThenLin (decoder P A.time l).M))
  apply SecondSearch.process (SearchWrapper.joint P.val) (fun z => encodeTuple (SearchWrapper.fields P.val d z.1 z.2 false))
    (fun z => {w | good P A.time l z.1 z.2 w}) (fun z => MasterSearch.emitted P z.1 z.2) A (decoder P A.time l).M
  rintro z raw ⟨m,sig,parsed,cap,len,hm,ha,hh⟩
  rw [decode P A.time l raw m sig parsed cap len hl,PMF.support_pure]
  apply Set.singleton_subset_iff.mpr
  refine ⟨(z.1:F P),(z.2:F P),?_,?_,?_⟩ <;> simp [ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hh,hm]

theorem cost (P : CP) (l d : ℕ) (E : Evaluator P.val) (A : Machine) :
    (solver P l d E A).cost≤factor P A.time l d E*A.cost := by
  have e := (Machine.cost_andThenLin_le_mul A (decoder P A.time l).M).trans (Nat.mul_le_mul_left _ (decoder P A.time l).cost)
  have h := (MasterSearch.cost P d E (A.andThenLin (decoder P A.time l).M)).trans (Nat.mul_le_mul_left _ e)
  exact h.trans_eq (by unfold factor;ring)

theorem bits (P : CP) (l d H s : ℕ) (hl : l≤CurveField.W P.val.q) (ds : List ℕ) (E : Evaluator P.val)
    (hard : dCDH.HardAt ⟨P.val,d,ds⟩ H) (A : Machine) (budget : 2^s*factor P A.time l d E≤2^H) :
    WinBits s A.cost (A.solveProb (game P A.time l d)) := by
  apply NumberKit.winBits_of_reduction (c:=1) (δ:=0) (by norm_num) (by norm_num) A.one_le_cost
    (by simpa using gain P l d hl ds E A) (cost P l d E A) (hard (solver P l d E A))
  simp only [one_mul,mul_zero,add_zero];exact_mod_cast budget
end Foundations.BonehBoyen.MasterForgery
