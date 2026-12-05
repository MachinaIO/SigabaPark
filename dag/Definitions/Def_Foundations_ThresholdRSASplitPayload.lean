import Definitions.Def_Foundations_ThresholdRSASplitHeader

/-! RSA auxiliary encryption with an arbitrary randomized symmetric body
machine, a single corrupted exponent and two signed-exponent response shares.
A shared sample of the preimage drives both the symmetric body and the header.
The output frames the symmetric ciphertext before the three header fields. -/
set_option maxHeartbeats 1200000
namespace Foundations.ThresholdRSASplitPayload
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Cslib.Probability Cslib.Probability.PMF
open RSAHashStages RSAHashWires ShamirRoot ThresholdRSASplitHeader
open SigabaNeo.Tape.Prog SigabaNeo.Tape Turing
abbrev Word := List Bool
open scoped ENNReal
variable {n : ℕ} [NeZero n]

def sizes (w e L : ℕ) := bytes [w,w,w]::widths w e L
def bundle (w : ℕ) := Expr.cat (.framed (tuple [.take w (.reg 1),.reg 4])) (.reg 0)
noncomputable def payload (rp : RSA.Params) (n e L : ℕ) (i : Fin 2) (F : Machine) :=
  let w := 2*rp.primeBits
  ShamirRoot.seq (save (widths w e L) .input (stage rp n e L i)) (ShamirRoot.seq
    (route (sizes w e L) (bundle w)) (first (width (bytes (sizes w e L)) (sizes w e L) (bundle w)) ⟨F,F.cost,le_rfl⟩))
def out (s h : Word) := MultiTapeTM.frame s++h

theorem conditional (rp : RSA.Params) (d e L : ℕ) (i : Fin 2) (u : ℤ) (m : Word) (x : ZMod n) (F : Machine)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hm : m.length=L)
    (hk : (ThresholdRSATwoFull.key d u i).natAbs<2^e) (key : ∀ y : ZMod n,(y^rp.e)^d=y) :
    let w := 2*rp.primeBits
    (payload rp n e L i F).M.run (encodeTuple (packet w e (ThresholdRSATwoFull.key d u i) m x))=
      (F.run (encodeTuple [toBits w x.val,m])).map (fun ct => out ct (header w u d (x^rp.e))) := by
  intro w
  let ws := packet w e (ThresholdRSATwoFull.key d u i) m x
  let h := header w u d (x^rp.e)
  have l : ws.map List.length=widths w e L := by simp [ws,widths,packet,hm]
  have hh : h.length=bytes [w,w,w] := by simp [h,header,enc_len,ThresholdRSAUnitTape.word]
  have ls : (h::ws).map List.length=sizes w e L := by simp [sizes,hh,l]
  have ha := save_run (widths w e L) .input (stage rp n e L i) ws h l
    (honest rp d e L i u m x hw hn he hm hk key)
  have hb := route_run _ (bundle w) _ ls
  let p := encodeTuple [toBits w x.val,m]
  have arg : eval id (encodeTuple (h::ws)) (h::ws) (bundle w)=MultiTapeTM.frame p++h := by
    simp [bundle,p,ws,packet,eval,frame_id,eval_tuple,ModArith.take_toBits _ _ _ (by omega : w≤w+1)]
  have bound := eval_len id (encodeTuple (h::ws)) (h::ws) (bundle w)
  rw [arg] at hb
  rw [payload,followed _ _ _ _ ha,followed _ _ _ _ hb,first]
  apply Carry.run_onFirst
  exact (by simpa [arg,enc_len,ls] using bound.le)

end Foundations.ThresholdRSASplitPayload
