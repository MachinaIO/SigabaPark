import Definitions.Def_Foundations_RSARevealDivisor
import Definitions.Def_Foundations_ThresholdRSAUnitTape

/-! # Recovering the interactive RSA challenge from the selected marked slot
A gcd on the supplied blinder selects division or factor recovery. Both
arms take the modulus, original challenge and forged preimage from tape. -/
namespace Foundations.RSARevealRecovery
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot RSATDF
abbrev W := List Bool
def ws (w a n y v : ℕ) := [toBits w a,toBits w n,toBits w y,toBits w v]
def ks (w : ℕ) := [w,w,w,w]
def headKs (w : ℕ) := 1::(2*w+2)::ks w
def quotient := tuple [.cat (.reg 2) (.reg 3),.literal [true],.reg 2,.reg 3,.reg 5,.literal [true]]
noncomputable def unit (w : ℕ) := seq (route (headKs w) quotient) (seq (signed w 1) (unbox w))
noncomputable def nonunit (rp : RSA.Params) (bs : Finset ℕ) :=
  seq (route (headKs (2*rp.primeBits)) (tuple [.reg 2,.reg 3,.reg 4])) (RSARevealDivisor.machine rp bs)
noncomputable def machine (rp : RSA.Params) (bs : Finset ℕ) :=
  let w:=2*rp.primeBits
  let K:=2*w+2
  seq (save (ks w) (.cat (.reg 0) (.reg 1)) (RSAHashPost.gcdStage w))
    (seq (save (K::ks w) (.cat (.reg 0) (.literal (toBits K 2))) (RSAHashUnitBranch.diff true K))
      (branch (bytes (headKs w)) (unit w) (nonunit rp bs)))
theorem select (rp : RSA.Params) (bs : Finset ℕ) (a n y v : ℕ) (hn : 1<n) (hw : n<2^(2*rp.primeBits))
    (ha : 0<a) (hal : a<n) :
    let w:=2*rp.primeBits
    let b:=decide (a.gcd n<2)
    (machine rp bs).M.run (encodeTuple (ws w a n y v))=
      (if b then unit w else nonunit rp bs).M.run
        (encodeTuple ([b]::toBits (2*w+2) (a.gcd n)::ws w a n y v)) := by
  dsimp only
  let w:=2*rp.primeBits
  let K:=2*w+2
  let vs:=ws w a n y v
  let g:=a.gcd n
  have len : vs.map List.length=ks w := by simp [vs,ws,ks]
  have gcd : (save (ks w) (.cat (.reg 0) (.reg 1)) (RSAHashPost.gcdStage w)).M.run (encodeTuple vs)=
      PMF.pure (encodeTuple (toBits K g::vs)) := by
    apply save_run _ _ _ _ _ len
    exact RSAHashGCD.run_machine w a n (hal.trans hw) hw hn
  have le : g<2^K := (Nat.gcd_le_left n ha).trans_lt (hal.trans (hw.trans_le
    (Nat.pow_le_pow_right (by decide) (show w≤K by dsimp [K];omega))))
  have cmp : (save (K::ks w) (.cat (.reg 0) (.literal (toBits K 2))) (RSAHashUnitBranch.diff true K)).M.run
      (encodeTuple (toBits K g::vs))=PMF.pure (encodeTuple ([decide (g<2)]::toBits K g::vs)) := by
    apply save_run _ _ _ _ _ (by simp [len])
    simpa [eval,RSAHashUnitBranch.diff] using RSAHashDifference.run_machine true K g 2 (by dsimp [K];omega)
      le ((by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [K];omega))) (by simp)
  change (machine rp bs).M.run (encodeTuple vs)=_
  rw [machine,followed _ _ _ _ gcd,followed _ _ _ _ cmp,branch_run _ _ _ _ (by simp [enc_len,len,headKs,K,w]),
    RSAHashSort.bit_tuple]

theorem divide {n : ℕ} [NeZero n] (rp : RSA.Params) (bs : Finset ℕ) (y : ℕ) (a v : (ZMod n)ˣ)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) :
    let w:=2*rp.primeBits
    (machine rp bs).M.run (encodeTuple (ws w (a:ZMod n).val n y (v:ZMod n).val))=
      PMF.pure (toBits w ((v/a : (ZMod n)ˣ):ZMod n).val) := by
  dsimp only
  let w:=2*rp.primeBits
  have hc:=ZMod.val_coe_unit_coprime a
  have pos : 0<(a:ZMod n).val := by
    by_contra! h;have e : (a:ZMod n).val=0 := by omega
    simp [e,Nat.coprime_zero_left] at hc;omega
  rw [select _ _ _ _ _ _ hn hw pos (ZMod.val_lt _),show (a:ZMod n).val.gcd n=1 from hc]
  let vs:=[true]::toBits (2*w+2) 1::ws w (a:ZMod n).val n y (v:ZMod n).val
  change (unit w).M.run (encodeTuple vs)=_
  have feed : (route (headKs w) quotient).M.run (encodeTuple vs)=PMF.pure
      (AccumulatorSignedPower.input w 1 n (v:ZMod n).val (a:ZMod n).val 1 true) := by
    rw [route_run _ _ _ (by simp [headKs,ks,vs,ws])]
    rfl
  have he:=ThresholdRSAUnitTape.signed w 1 hw hn a v (-1) (by decide)
  simp only [zpow_neg_one,←div_eq_mul_inv] at he
  rw [unit,followed _ _ _ _ feed,followed _ _ _ _ he]
  exact AccumulatorBinding.unbox_run w _
theorem factor (rp : RSA.Params) (bs : Finset ℕ) (p q x a v : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q)
    (hpos : 0<a) (hl : a<p*q) (hnc : ¬a.Coprime (p*q)) :
    let w:=2*rp.primeBits
    (machine rp bs).M.run (encodeTuple (ws w a (p*q) (x^rp.e%(p*q)) v))=PMF.pure (toBits w x) := by
  dsimp only
  obtain ⟨hp,hq,_,_,hw⟩:=MachAssembly.primePairs_facts hpq
  have hn : 1<p*q := by nlinarith [hp.two_le,hq.two_le]
  have ng : ¬a.gcd (p*q)<2 := by change a.gcd (p*q)≠1 at hnc;have := Nat.gcd_pos_of_pos_left (p*q) hpos;omega
  rw [select _ _ _ _ _ _ hn hw hpos hl]
  simp only [ng,decide_false,ite_false,Bool.false_eq_true]
  rw [nonunit,followed _ _ _ _ (route_run _ _ _ (by simp [ws,ks,headKs]))]
  exact RSARevealDivisor.decode rp bs p q x a ha hg hb hpq hx hpos hl hnc
end Foundations.RSARevealRecovery
