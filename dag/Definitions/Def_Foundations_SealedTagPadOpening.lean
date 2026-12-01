import Definitions.Def_Foundations_SealedTagPadSigner
import Definitions.Def_Foundations_SealedTagSigningGate
import Definitions.Def_Foundations_SealedTagOpeningGame

/-! Cost the terminal post-lookup MAC verification on the opened message and tag. -/
namespace Foundations.SealedTagPadOpening
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM CSM TDFExchange
open SealedTagOneSignature (W)
open RevocationTree.Call (single singleCost single_cost)
def layout (B : ℕ) (pw k : W) : Prog 42 :=
  putW 3 pw ⨾ putW 4 k ⨾ .prim (.copy 5 1) ⨾ .prim (.copy 6 2) ⨾ frmL 7 B [3,4,5,6] ⨾ frmL 41 (8*B+4) [7,8]
noncomputable def prepP (p : MAC.Params) (B : ℕ) (k : W) : Prog 42 :=
  .prim (.copy 39 1) ⨾ OneAssociatedHostGate.scan (SealedTagSigningGate.forms p) ⨾ .prim (.copy 8 41) ⨾
    .prim (.clear 41) ⨾ layout B (MAC.paramsWord p) k
noncomputable def prep (p : MAC.Params) (B : ℕ) (k : W) := parseM [1,2] (prepP p B k) (B+1) (4*B+2)
theorem shape (p : MAC.Params) (B : ℕ) (k : W) : (prepP p B k).LoopFree ∧ (prepP p B k).CoinFree := by
  have g := OneAssociatedHostGate.shape (SealedTagSigningGate.forms p)
  refine ⟨⟨trivial,g.1,trivial,trivial,loopFree_putW ..,loopFree_putW ..,trivial,trivial,lf_frmL ..,lf_frmL ..⟩,?_⟩
  simp only [prepP,layout,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨trivial,g.2,trivial,trivial,coinFree_putW ..,coinFree_putW ..,trivial,trivial,cf_frmL ..,cf_frmL ..⟩
theorem prepared (p : MAC.Params) (B : ℕ) (k m tag : W) (hp : (MAC.paramsWord p).length≤B) (hk : k.length≤B)
    (hm : m.length≤B) (ht : tag.length≤B) :
    (prep p B k).run (encodeTuple [m,tag])=PMF.pure (encodeTuple [encodeTuple [MAC.paramsWord p,k,m,tag],EtMM.flagW (decide (MAC.IsMsg p m))]) := by
  rw [prep,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  let a := (Prim.copy (39:Fin 42) 1).apply (ld [1,2] [m,tag])
  let z := (OneAssociatedHostGate.scan (SealedTagSigningGate.forms p)).run a
  have g := OneAssociatedHostGate.law (SealedTagSigningGate.forms p) a
  have flag : z 41=EtMM.flagW (decide (MAC.IsMsg p m)) := by simpa [z,a,ld,updApp,Prim.apply,SealedTagSigningGate.admits] using g.1
  have len : (z 41).length≤1 := by rw [flag];cases decide (MAC.IsMsg p m) <;> decide
  have other (i : Fin 42) (hi : i≠30) (hj : i≠41) : z i=a i := g.2 i hi hj
  have hm' : z 1=m := (other 1 (by decide) (by decide)).trans rfl
  have ht' : z 2=tag := (other 2 (by decide) (by decide)).trans rfl
  have h₇ : z 7=[] := (other 7 (by decide) (by decide)).trans rfl
  apply congrArg PMF.pure
  simp only [prepP,run_seq,run_prim]
  change (layout B _ _).run ((Prim.clear (41:Fin 42)).apply ((Prim.copy (8:Fin 42) 41).apply z)) 41=_
  rw [layout,run_seq,run_putW,run_seq,run_putW,run_seq,run_prim,run_seq,run_prim,run_seq,
    run_frmL_full 7 B [3,4,5,6] _ (by decide) (by decide) (by simp [Prim.apply,hm',ht',hp,hk,hm,ht]),
    run_frmL_full 41 (8*B+4) [7,8] _ (by decide) (by decide)
      (by simp [Prim.apply,clrL,hm',ht',h₇,GGM.length_encodeTuple'];omega)]
  simp [Prim.apply,clrL,hm',ht',h₇,flag]
def decideP : Prog 42 := putW 3 [true] ⨾ .ifBit 2 (.prim (.eq 1 3 41)) (putW 41 [false])
noncomputable def decideM (B : ℕ) := parseM [1,2] decideP (B+2) (4*B+4)
theorem decision (B : ℕ) (raw : W) (admit : Bool) (hr : raw.length≤B) :
    (decideM B).run (encodeTuple [raw,EtMM.flagW admit])=PMF.pure [admit && MAC.Accepts raw] := by
  have h : decideP.LoopFree ∧ decideP.CoinFree :=
    ⟨⟨loopFree_putW ..,trivial,loopFree_putW ..⟩,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨rfl,coinFree_putW ..⟩⟩⟩
  have hf : (EtMM.flagW admit).length≤1 := by cases admit <;> decide
  rw [decideM,run_parseM _ (by unfold Reserved;decide) _ h.1 h.2 _ _ _ rfl (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  cases admit <;> simp [decideP,run_seq,run_putW,run_ifBit,run_prim,EtMM.flagW,hd,ld,updApp,Prim.apply,MAC.Accepts]
noncomputable def verifier (p : MAC.Params) (I : Impl MAC.sig) (B : ℕ) (k : W) :=
  (prep p B k).andThenLin ((Carry.onFirst (single (I.machine MAC.Alg.verify)) (32*(B+1))).andThenLin (decideM (I.machine MAC.Alg.verify).time))
theorem verified (p : MAC.Params) (I : Impl MAC.sig) (B : ℕ) (k m tag : W)
    (hp : (MAC.paramsWord p).length≤B) (hk : k.length≤B) (hm : m.length≤B) (ht : tag.length≤B) :
    (verifier p I B k).run (encodeTuple [m,tag])=
      (MAC.forgeryWins p I k [] (encodeTuple [m,tag])).map (fun b => [b]) := by
  let arg := encodeTuple [MAC.paramsWord p,k,m,tag]
  let flag := EtMM.flagW (decide (MAC.IsMsg p m))
  have hf : flag.length≤1 := by dsimp [flag];cases decide (MAC.IsMsg p m) <;> decide
  have call : (single (I.machine MAC.Alg.verify)).run arg=MAC.verify p I k m tag := by
    rw [RevocationTree.Call.single_run,MAC.verify,Glue.out1_eq_map _ _ rfl]
  rw [verifier,Machine.run_andThenLin,prepared p B k m tag hp hk hm ht,PMF.pure_bind,Machine.run_andThenLin,encodeTuple_cons,
    Carry.run_onFirst _ _ arg (encodeTuple [flag]) (by simp [arg,MultiTapeTM.length_frame,GGM.length_encodeTuple'];omega),call,PMF.bind_map]
  have bound (raw : W) (h : raw∈(MAC.verify p I k m tag).support) : raw.length≤(I.machine MAC.Alg.verify).time := by
    rw [←call,RevocationTree.Call.single_run] at h
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    exact (ElGamalM.length_dec1_le _).trans (ElGamalM.length_le_time_of_mem _ _ _ hy)
  rw [MAC.forgeryWins,EtM.decodeArgs_pair]
  by_cases yes : MAC.IsMsg p m
  · simp only [yes,List.not_mem_nil,not_false_eq_true,and_self,ite_true,MAC.accepts,PMF.map_comp]
    rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro raw hr
    simpa [flag,yes,encodeTuple_cons,Function.comp_def] using decision _ raw (decide (MAC.IsMsg p m)) (bound raw hr)
  · simp only [yes,false_and,ite_false,PMF.pure_map]
    rw [←PMF.bind_const (MAC.verify p I k m tag) (PMF.pure [false])]
    apply Probability.PMF.bind_congr_on_support
    intro raw hr
    simpa [flag,yes,encodeTuple_cons,Function.comp_def] using decision _ raw (decide (MAC.IsMsg p m)) (bound raw hr)
noncomputable def machine (p : MAC.Params) (I : Impl MAC.sig) (k : W) (B n t : ℕ) :=
  (SealedTagExtraction.machine n t).andThenLin (verifier p I B k)
theorem opening (p : MAC.Params) (I : Impl MAC.sig) (k u pad : W) (B n t : ℕ) (hp : (MAC.paramsWord p).length≤B)
    (hk : k.length≤B) (hu : u.length≤n) (hn : n≤B) (hw : pad.length≤n) :
    (machine p I k B n t).run (encodeTuple [u,pad])=(SealedTagOpeningGame.openWith p I k t u pad).map (fun b => [b]) := by
  rw [machine,Machine.run_andThenLin,SealedTagExtraction.law n t u pad hu hw,PMF.pure_bind]
  apply verified p I B k _ _ hp hk
  · simp [SealedTagExtraction.candidate,SealedTagExtraction.plain,OTP.length_xorWord];omega
  · simp [SealedTagExtraction.candidate,SealedTagExtraction.plain,OTP.length_xorWord];omega
end Foundations.SealedTagPadOpening
