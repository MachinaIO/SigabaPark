import Definitions.Def_Foundations_Impl_DDHOT_Frames

/-! # The four bit OT tape programs

Each program parses the outer parameter and input frames. Group arithmetic uses
one additional high bit on each residue. S2 uses one shared exponent for both
ciphertexts; R2 compares the selected word to the Diffie-Hellman pad.
-/
namespace Foundations.DDHOT.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing
open DHM SchnorrM SchnorrM.SchnorrImpl ElGamalM ElGamalM.ElG NumberKit

def cap (P : DLog.ZpParams) (k t : ℕ) := 32*(P.width+k+t+1)

def bitBase (src dst : Fin 42) : Prog 42 :=
  .ifBit src (.prim (.copy dst 6)) (.prim (.copy dst 4))

def nested (P : DLog.ZpParams) (regs : List (Fin 42)) : Prog 42 :=
  packFrames 30 (regs.map fun j => (j,P.width)) ⨾
    packFrames 1 [(30,regs.length*(2*P.width+1))]

def receiverOut (P : DLog.ZpParams) : Prog 42 :=
  GlueP.mvL 30 18 P.width ⨾
    .ifBit 11 (.prim (.eq 30 17 29)) (.prim (.eq 30 16 29)) ⨾
    .ifBit 29 (emitW 1 (encodeTuple [[false]])) (emitW 1 (encodeTuple [[true]]))

theorem lf_nested (P : DLog.ZpParams) (regs) : (nested P regs).LoopFree := ⟨lf_packFrames ..,lf_packFrames ..⟩
theorem cf_nested (P : DLog.ZpParams) (regs) : (nested P regs).CoinFree := cf_seq (cf_packFrames ..) (cf_packFrames ..)
theorem lf_receiverOut (P : DLog.ZpParams) : (receiverOut P).LoopFree :=
  ⟨GlueP.lf_mvL ..,⟨trivial,trivial⟩,lf_emitW' ..,lf_emitW' ..⟩
theorem cf_receiverOut (P : DLog.ZpParams) : (receiverOut P).CoinFree := by
  apply cf_seq (GlueP.cf_mvL ..)
  apply cf_seq (by rfl)
  have e0 := cf_emitW (1 : Fin 42) (encodeTuple [[false]])
  have e1 := cf_emitW (1 : Fin 42) (encodeTuple [[true]])
  simp only [Prog.CoinFree,Prog.coinFreeB] at *; simp [e0,e1]

def s1Setup (P : DLog.ZpParams) (k t : ℕ) : Prog 42 :=
  setupC P ⨾
  GlueP.rdL 0 18 (cap P k t) [10,11,12,13] ⨾
  GlueP.mvL 14 13 t
def s1Map0 : Fin 28 → Fin 42 :=
  ![15,6,14,5,4,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
def s1Core : Prog 42 := map s1Map0 ModArith.powModP
def s1Post (P : DLog.ZpParams) : Prog 42 := packFrames 1 [(15,P.width)]

theorem s1Shape (P : DLog.ZpParams) (k t : ℕ) :
    Shape 0 (s1Setup P k t) s1Core (s1Post P)
      (1+pcount (s1Setup P k t)) (pcount (s1Post P)) where
  lf_setup := ⟨lf_setupC _,GlueP.lf_rdL ..,GlueP.lf_mvL ..⟩
  cf_setup := cf_seq (cf_setupC _) (cf_seq (GlueP.cf_rdL ..) (GlueP.cf_mvL ..))
  wf_setup := wf_of_lf _ ⟨lf_setupC _,GlueP.lf_rdL ..,GlueP.lf_mvL ..⟩
  ng_core := rfl
  wf_core := WF.map (show Function.Injective s1Map0 by decide) ModArith.wf_powModP
  tbC_core := by simp only [s1Core,tbC,Prog.tbC_map,ModArith.tbC_powModP]; decide
  tbD_core := by simp only [s1Core,tbD,Prog.tbD_map,ModArith.tbD_powModP]; decide
  lf_post := lf_packFrames ..
  cf_post := cf_packFrames ..
  wf_post := wf_of_lf _ (lf_packFrames .. : (s1Post P).LoopFree)
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def s1M (P : DLog.ZpParams) (k t : ℕ) : Machine :=
  machB 0 (s1Setup P k t) s1Core (s1Post P) (cap P k t)

theorem s1Cost (P : DLog.ZpParams) (k t : ℕ) :
    (s1M P k t).cost ≤ ElG.KM * (P.width+k+t+1)^4 := by
  apply machCost (s1Shape P k t)
  · simp only [s1Core,Prog.size,Prog.size_map,(ModArith.bounds_powModP 0).2.2]; decide
  · omega
  · simp [s1Setup,pcount,pcount_setupC,GlueP.pcount_rdL,GlueP.pcount_mvL,GlueP.pcount_dropL,bitBase,cap]; omega
  · simp [s1Post,nested,receiverOut,pcount,count_packFrames,GlueP.pcount_mvL,pcount_emitW,
      encodeTuple_cons,encodeTuple_nil,Prog.length_frame]; omega
  · unfold cap; omega
def r1Setup (P : DLog.ZpParams) (k t : ℕ) : Prog 42 :=
  setupC P ⨾
  GlueP.rdL 0 18 (cap P k t) [10,11,12,13] ⨾
  .prim (.snoc 13 false)
def r1Map0 : Fin 28 → Fin 42 :=
  ![14,6,12,5,4,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
def r1Map1 : Fin 28 → Fin 42 :=
  ![15,14,7,5,13,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
def r1Core : Prog 42 := map r1Map0 ModArith.powModP ⨾ map r1Map1 ModArith.powModP
def r1Post (P : DLog.ZpParams) : Prog 42 := .ifBit 11 (nested P [15,14]) (nested P [14,15])

theorem r1Shape (P : DLog.ZpParams) (k t : ℕ) :
    Shape 0 (r1Setup P k t) r1Core (r1Post P)
      (1+pcount (r1Setup P k t)) (pcount (r1Post P)) where
  lf_setup := ⟨lf_setupC _,GlueP.lf_rdL ..,trivial⟩
  cf_setup := cf_seq (cf_setupC _) (cf_seq (GlueP.cf_rdL ..) ((by rfl)))
  wf_setup := wf_of_lf _ ⟨lf_setupC _,GlueP.lf_rdL ..,trivial⟩
  ng_core := rfl
  wf_core := ⟨WF.map (show Function.Injective r1Map0 by decide) ModArith.wf_powModP,WF.map (show Function.Injective r1Map1 by decide) ModArith.wf_powModP⟩
  tbC_core := by simp only [r1Core,tbC,Prog.tbC_map,ModArith.tbC_powModP]; decide
  tbD_core := by simp only [r1Core,tbD,Prog.tbD_map,ModArith.tbD_powModP]; decide
  lf_post := ⟨lf_nested ..,lf_nested ..⟩
  cf_post := by have e := cf_nested P [15,14]; have f := cf_nested P [14,15]; simpa only [r1Post,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true] using And.intro e f
  wf_post := wf_of_lf _ (⟨lf_nested ..,lf_nested ..⟩ : (r1Post P).LoopFree)
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def r1M (P : DLog.ZpParams) (k t : ℕ) : Machine :=
  machB 0 (r1Setup P k t) r1Core (r1Post P) (cap P k t)

theorem r1Cost (P : DLog.ZpParams) (k t : ℕ) :
    (r1M P k t).cost ≤ ElG.KM * (P.width+k+t+1)^4 := by
  apply machCost (r1Shape P k t)
  · simp only [r1Core,Prog.size,Prog.size_map,(ModArith.bounds_powModP 0).2.2]; decide
  · omega
  · simp [r1Setup,pcount,pcount_setupC,GlueP.pcount_rdL,GlueP.pcount_mvL,GlueP.pcount_dropL,bitBase,cap]; omega
  · simp [r1Post,nested,receiverOut,pcount,count_packFrames,GlueP.pcount_mvL,pcount_emitW,
      encodeTuple_cons,encodeTuple_nil,Prog.length_frame]; omega
  · unfold cap; omega
def s2Setup (P : DLog.ZpParams) (k t : ℕ) : Prog 42 :=
  setupC P ⨾
  GlueP.rdL 0 18 (cap P k t) [10,11,12,13,14] ⨾
  GlueP.rdL 14 18 (cap P k t) [15,16] ⨾
  .prim (.snoc 15 false) ⨾
  .prim (.snoc 16 false) ⨾
  GlueP.dropL 13 t ⨾
  bitBase 11 10 ⨾
  bitBase 12 14
def s2Map0 : Fin 28 → Fin 42 :=
  ![17,6,13,5,4,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
def s2Map1 : Fin 28 → Fin 42 :=
  ![7,15,13,5,10,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
def s2Map2 : Fin 28 → Fin 42 :=
  ![8,16,13,5,14,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
def s2Core : Prog 42 := map s2Map0 ModArith.powModP ⨾ map s2Map1 ModArith.powModP ⨾ map s2Map2 ModArith.powModP
def s2Post (P : DLog.ZpParams) : Prog 42 := nested P [17,7,8]

theorem s2Shape (P : DLog.ZpParams) (k t : ℕ) :
    Shape 0 (s2Setup P k t) s2Core (s2Post P)
      (1+pcount (s2Setup P k t)) (pcount (s2Post P)) where
  lf_setup := ⟨lf_setupC _,GlueP.lf_rdL ..,GlueP.lf_rdL ..,trivial,trivial,GlueP.lf_dropL ..,⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
  cf_setup := cf_seq (cf_setupC _) (cf_seq (GlueP.cf_rdL ..) (cf_seq (GlueP.cf_rdL ..) (cf_seq ((by rfl)) (cf_seq ((by rfl)) (cf_seq (GlueP.cf_dropL ..) (cf_seq ((by rfl)) ((by rfl))))))))
  wf_setup := wf_of_lf _ ⟨lf_setupC _,GlueP.lf_rdL ..,GlueP.lf_rdL ..,trivial,trivial,GlueP.lf_dropL ..,⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
  ng_core := rfl
  wf_core := ⟨WF.map (show Function.Injective s2Map0 by decide) ModArith.wf_powModP,WF.map (show Function.Injective s2Map1 by decide) ModArith.wf_powModP,WF.map (show Function.Injective s2Map2 by decide) ModArith.wf_powModP⟩
  tbC_core := by simp only [s2Core,tbC,Prog.tbC_map,ModArith.tbC_powModP]; decide
  tbD_core := by simp only [s2Core,tbD,Prog.tbD_map,ModArith.tbD_powModP]; decide
  lf_post := lf_nested ..
  cf_post := cf_nested ..
  wf_post := wf_of_lf _ (lf_nested .. : (s2Post P).LoopFree)
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def s2M (P : DLog.ZpParams) (k t : ℕ) : Machine :=
  machB 0 (s2Setup P k t) s2Core (s2Post P) (cap P k t)

theorem s2Cost (P : DLog.ZpParams) (k t : ℕ) :
    (s2M P k t).cost ≤ ElG.KM * (P.width+k+t+1)^4 := by
  apply machCost (s2Shape P k t)
  · simp only [s2Core,Prog.size,Prog.size_map,(ModArith.bounds_powModP 0).2.2]; decide
  · omega
  · simp [s2Setup,pcount,pcount_setupC,GlueP.pcount_rdL,GlueP.pcount_mvL,GlueP.pcount_dropL,bitBase,cap]; omega
  · simp [s2Post,nested,receiverOut,pcount,count_packFrames,GlueP.pcount_mvL,pcount_emitW,
      encodeTuple_cons,encodeTuple_nil,Prog.length_frame]; omega
  · unfold cap; omega
def r2Setup (P : DLog.ZpParams) (k t : ℕ) : Prog 42 :=
  setupC P ⨾
  GlueP.rdL 0 18 (cap P k t) [10,11,12,13,14] ⨾
  GlueP.rdL 14 18 (cap P k t) [15,16,17] ⨾
  .prim (.snoc 15 false)
def r2Map0 : Fin 28 → Fin 42 :=
  ![18,15,12,5,4,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
def r2Core : Prog 42 := map r2Map0 ModArith.powModP
def r2Post (P : DLog.ZpParams) : Prog 42 := receiverOut P

theorem r2Shape (P : DLog.ZpParams) (k t : ℕ) :
    Shape 0 (r2Setup P k t) r2Core (r2Post P)
      (1+pcount (r2Setup P k t)) (pcount (r2Post P)) where
  lf_setup := ⟨lf_setupC _,GlueP.lf_rdL ..,GlueP.lf_rdL ..,trivial⟩
  cf_setup := cf_seq (cf_setupC _) (cf_seq (GlueP.cf_rdL ..) (cf_seq (GlueP.cf_rdL ..) ((by rfl))))
  wf_setup := wf_of_lf _ ⟨lf_setupC _,GlueP.lf_rdL ..,GlueP.lf_rdL ..,trivial⟩
  ng_core := rfl
  wf_core := WF.map (show Function.Injective r2Map0 by decide) ModArith.wf_powModP
  tbC_core := by simp only [r2Core,tbC,Prog.tbC_map,ModArith.tbC_powModP]; decide
  tbD_core := by simp only [r2Core,tbD,Prog.tbD_map,ModArith.tbD_powModP]; decide
  lf_post := lf_receiverOut _
  cf_post := cf_receiverOut _
  wf_post := wf_of_lf _ (lf_receiverOut _ : (r2Post P).LoopFree)
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def r2M (P : DLog.ZpParams) (k t : ℕ) : Machine :=
  machB 0 (r2Setup P k t) r2Core (r2Post P) (cap P k t)

theorem r2Cost (P : DLog.ZpParams) (k t : ℕ) :
    (r2M P k t).cost ≤ ElG.KM * (P.width+k+t+1)^4 := by
  apply machCost (r2Shape P k t)
  · simp only [r2Core,Prog.size,Prog.size_map,(ModArith.bounds_powModP 0).2.2]; decide
  · omega
  · simp [r2Setup,pcount,pcount_setupC,GlueP.pcount_rdL,GlueP.pcount_mvL,GlueP.pcount_dropL,bitBase,cap]; omega
  · simp [r2Post,nested,receiverOut,pcount,count_packFrames,GlueP.pcount_mvL,pcount_emitW,
      encodeTuple_cons,encodeTuple_nil,Prog.length_frame]; omega
  · unfold cap; omega
end Foundations.DDHOT.Tape
