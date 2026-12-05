import Definitions.Def_Foundations_RSAFDHIntervalSign
import Definitions.Def_Foundations_GQTape
import Definitions.Def_Foundations_Impl_RSAHashUnitBranch
/-! # RSA interval verification over canonical numeric fields
The native machine first tests the candidate against the runtime modulus,
then compares its public power with the one-based digest. Both zero and
nonunit candidates pass through the ordinary residue computation. -/
namespace Foundations.RSAFDHIntervalCheck
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib ROM
open ShamirRoot RSAHashStages RSAHashWires GGMHM GlueP ElGamalM
def incP (L : ℕ) : SigabaNeo.Tape.Prog 42 :=
  .prim (.copy 24 0) ⨾ .prim (.snoc 25 true) ⨾ CWA.addP L ⨾ .prim (.copy 41 26)
private theorem incFlags (L : ℕ) : (incP L).LoopFree ∧ (incP L).CoinFree :=
  ⟨⟨trivial,trivial,CWA.lf_addP _,trivial⟩,by simpa [incP,Prog.CoinFree,Prog.coinFreeB] using CWA.cf_addP L⟩
noncomputable def inc (L : ℕ) : Stage :=
  ⟨boundedM (incP L) L,_,cost_boundedM_le _ (incFlags _).1 _⟩
theorem incRun (L : ℕ) (y : Word) (hy : y.length≤L) :
    (inc L).M.run y=PMF.pure (toBits L (val y+1)) := by
  rw [inc,run_boundedM _ (incFlags _).1 (incFlags _).2,List.take_of_length_le (by omega)]
  simp only [incP,run_seq,run_prim,Prim.apply]
  rw [CWA.run_addP _ _ (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore])]
  simp [inputStore,CarterWegman.addTag,CarterWegman.wordVal_eq_val,val_cons]
def ks (L w : ℕ) := [1,L,L,w]
def powArg (L e : ℕ) := tuple [.reg 2,.literal (toBits L 1),.reg 3,.literal (toBits e.size e)]
noncomputable def checked (L w e : ℕ) : Stage :=
  let k := 1::ks L w
  seq (save k (powArg L e) (GQTape.powStage L e.size))
    (seq (save (L::k) (.reg 5) (inc L))
       (seq (route (L::L::k) (tuple [.reg 0,.reg 1])) (GQTape.compareWords L)))
noncomputable def machine (L w e : ℕ) : Stage :=
  let k := ks L w
  seq (save k (.cat (.reg 2) (.reg 1)) (RSAHashUnitBranch.diff true L))
    (branch (bytes (1::k)) (checked L w e) (route (1::k) (.literal (encodeTuple [[false]]))))
theorem checkRun (L w n e a : ℕ) (y : Word) (hw : n<2^L) (hn : 1<n) (ha : a<2^L)
    (hy : y.length=w) (interval : 2^w<n) :
    (machine L w e).M.run (encodeTuple [[true],toBits L n,toBits L a,y]) =
      PMF.pure (encodeTuple [[decide (a<n ∧ a^e%n=val y+1)]]) := by
  let ws := [[true],toBits L n,toBits L a,y]
  have len : ws.map List.length=ks L w := by simp [ws,ks,hy]
  have lp : 0<L := by by_contra! h; simp [show L=0 by omega] at hw;omega
  let good := decide (a<n)
  let inw := [good]::ws
  have cmp : (RSAHashUnitBranch.diff true L).M.run (eval id (encodeTuple ws) ws (.cat (.reg 2) (.reg 1))) =
      PMF.pure [good] := by
    simpa [eval,ws,good,RSAHashUnitBranch.diff] using RSAHashDifference.run_machine true L a n lp ha hw (by simp)
  have head := save_run (ks L w) _ _ ws [good] len cmp
  have klen : inw.map List.length=1::ks L w := by simp [inw,len]
  rw [machine,followed _ _ _ _ head,branch_run _ _ _ _ (by rw [enc_len];exact congrArg bytes klen)]
  change (if good then checked L w e else route (1::ks L w) (.literal (encodeTuple [[false]]))).M.run (encodeTuple inw)=_
  by_cases ok : a<n
  · rw [show good=true by simp [good,ok],if_pos rfl]
    have target : val y+1<n := by have h:=val_lt y;rw [hy] at h;omega
    have wl : w≤L := by by_contra! gt;have := Nat.pow_le_pow_right (by decide : 0<2) gt.le;omega
    let img := toBits L (a^e%n)
    have calcPow : (GQTape.powStage L e.size).M.run (eval id (encodeTuple inw) inw (powArg L e))=PMF.pure img := by
      rw [GQTape.powStage]
      have exp := AccumulatorPower.run_machine L e.size n 1 a e hw hn ok (Nat.lt_size_self e)
      simp only [one_mul] at exp
      rw [followed _ _ _ (encodeTuple [img]) (by simpa [powArg,eval,tuple,inw,ws,AccumulatorPower.input,img,encodeTuple_cons,encodeTuple_nil,frame,Turing.MultiTapeTM.frame] using exp)]
      apply AccumulatorBinding.unbox_run
    let next := img::inw
    have nlen : next.map List.length=L::1::ks L w := by simp [next,img,klen]
    have bump : (inc L).M.run (eval id (encodeTuple next) next (.reg 5))=PMF.pure (toBits L (val y+1)) := by
      simpa [eval,next,inw,ws] using incRun L y (hy ▸ wl)
    let v := toBits L (val y+1)
    have vl : (v::next).map List.length=L::L::1::ks L w := by simp [v,nlen]
    rw [checked,followed _ _ _ _ (save_run _ _ _ _ _ klen calcPow),followed _ _ _ _ (save_run _ _ _ next v nlen bump),
      followed _ _ _ _ (route_run _ _ _ vl)]
    change (GQTape.compareWords L).M.run (encodeTuple [v,img])=_
    rw [GQTape.compare_run _ _ _ (by simp [v]) (by simp [img])]
    have same : v=img ↔ a^e%n=val y+1 := by
      simp only [v,img,RSATDF.FSI.toBits_inj' (target.trans hw) ((Nat.mod_lt _ (by omega)).trans hw),eq_comm]
    simp [same,ok]
  · rw [show good=false by simp [good,ok]]
    simpa [eval,ok] using route_run (1::ks L w) (.literal (encodeTuple [[false]])) inw klen
end Foundations.RSAFDHIntervalCheck
