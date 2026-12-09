import Definitions.Def_Foundations_ThresholdRSAResidueTape

/-! Exercise 22.9. One concrete RSA server on unit requests. Both signed
share exponents, base and modulus are supplied on the input tapes. The
machine produces both response components and is independent of all keys. -/
namespace Foundations.ThresholdRSAResponsePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot
open ThresholdRSAUnitTape (word)
variable {n : ℕ} [NeZero n]

def widths (w e : ℕ) := [w,w,1,e,1,e]
def arg (w start which : ℕ) :=
  let m := Expr.reg start
  let a := Expr.reg (start+1)
  Expr.cat (.framed (.cat a m)) (tuple [.reg (start+2+2*which),a,m,.literal (toBits w 1),.reg (start+3+2*which)])
noncomputable def powerStage (w e : ℕ) := ShamirRoot.seq (signed w e) (unbox w)
noncomputable def server (w e : ℕ) :=
  let ks := widths w e
  ShamirRoot.seq (save ks (arg w 0 0) (powerStage w e)) (ShamirRoot.seq
    (save (w::ks) (arg w 1 1) (powerStage w e)) (route (w::w::ks) (tuple [.reg 1,.reg 0])))

def fields (w e : ℕ) (c : (ZMod n)ˣ) (k : ℤ × ℤ) :=
  [toBits w n,word w c,[decide (k.1<0)],toBits e k.1.natAbs,[decide (k.2<0)],toBits e k.2.natAbs]

theorem one (w e : ℕ) (c : (ZMod n)ˣ) (z : ℤ) (hw : n<2^w) (hn : 1<n) (hz : z.natAbs<2^e) :
    (powerStage w e).M.run (AccumulatorSignedPower.input w e n 1 (c:ZMod n).val z.natAbs (decide (z<0)))=
      PMF.pure (word w (c^z)) := by
  have h := ThresholdRSAUnitTape.signed w e hw hn c 1 z hz
  simp [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] at h
  rw [powerStage,followed _ _ _ _ h]
  exact AccumulatorBinding.unbox_run ..

theorem run (w e : ℕ) (c : (ZMod n)ˣ) (k : ℤ × ℤ) (hw : n<2^w) (hn : 1<n)
    (h1 : k.1.natAbs<2^e) (h2 : k.2.natAbs<2^e) :
    (server w e).M.run (encodeTuple (fields w e c k)) =
      PMF.pure (encodeTuple [word w (ThresholdRSAThree.response c k).1,word w (ThresholdRSAThree.response c k).2]) := by
  let ws := fields w e c k
  let z := word w (c^k.1)
  let y := word w (c^k.2)
  have hh : ws.map List.length=widths w e := by simp [ws,fields,widths,word]
  have hh' : (z::ws).map List.length=w::widths w e := by simp [z,word,hh]
  have h := one w e c k.1 hw hn h1
  have h' := one w e c k.2 hw hn h2
  have a : eval id (encodeTuple ws) ws (arg w 0 0) =
    AccumulatorSignedPower.input w e n 1 (c:ZMod n).val k.1.natAbs (decide (k.1<0)) := by
    simp [arg,ws,fields,word,eval,frame_id,AccumulatorSignedPower.input,AccumulatorSignedPower.rest]
  have b : eval id (encodeTuple (z::ws)) (z::ws) (arg w 1 1) =
    AccumulatorSignedPower.input w e n 1 (c:ZMod n).val k.2.natAbs (decide (k.2<0)) := by
    simp [arg,ws,fields,word,eval,frame_id,AccumulatorSignedPower.input,AccumulatorSignedPower.rest]
  rw [← a] at h
  rw [← b] at h'
  have ha := save_run _ _ _ ws z hh h
  have hb := save_run _ _ _ (z::ws) y hh' h'
  change (server w e).M.run (encodeTuple ws)=_
  rw [server,followed _ _ _ _ ha,followed _ _ _ _ hb]
  exact route_run _ _ _ (by simp [y,word,hh'])

end Foundations.ThresholdRSAResponsePort
