import Definitions.Def_Foundations_SAEPTerminalUnblind
import Definitions.Def_Foundations_AdditivePad_Machines

/-! Convert a bounded predictor integer and the Euclidean answer into the
RSA response. Addition retains carries when the predictor exceeds k bits. -/
namespace Foundations.SAEPTerminalNumerator
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing RSAHashStages RSAHashWires ShamirRoot MerkleBounds
def bits (w k t : ℕ) := w+k+t+1
def room (w k t : ℕ) := AdditivePad.width (2^bits w k t)
def sizes (w t : ℕ) := [1,w,w,t,w]
def feed (w k t : ℕ) : Expr :=
  .cat (.cat (.reg 3) (.literal (List.replicate (room w k t-t) false)))
    (.cat (.cat (.literal (List.replicate k false)) (.reg 4)) (.literal (List.replicate (room w k t-(k+w)) false)))
def pack : Expr := tuple [.reg 1,.reg 2,.reg 3,.reg 0]
noncomputable def addStage (d : ℕ) : Stage := ⟨AdditivePad.machine (2^d) false,_,AdditivePad.cost ..⟩
noncomputable def finish (w d : ℕ) : Stage := ⟨(SAEPTerminalUnblind.finish w d).M,_,le_rfl⟩
noncomputable def algorithm (w k t : ℕ) :=
  ShamirRoot.seq (save (sizes w t) (feed w k t) (addStage (bits w k t)))
    (ShamirRoot.seq (route (room w k t::sizes w t) pack) (finish w (room w k t)))
theorem output (w k t n r j : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w)
    (hr : r<2^t) (hj : j<2^w) (ok : Bool) (u : (ZMod n)ˣ) :
    (algorithm w k t).M.run (encodeTuple [[ok],toBits w n,toBits w (u:ZMod n).val,toBits t r,toBits w j]) =
      PMF.pure (if ok then toBits w ((↑(u⁻¹):ZMod n)*((r+2^k*j:ℕ):ZMod n)).val else []) := by
  let d := bits w k t
  let D := room w k t
  let X := r+2^k*j
  let ws := [[ok],toBits w n,toBits w (u:ZMod n).val,toBits t r,toBits w j]
  have cap : D=d+2 := by simp [D,room,d,AdditivePad.width,Nat.size_pow,Nat.add_assoc]
  have lt : t≤D := by dsimp [d,bits] at cap;omega
  have lw : k+w≤D := by dsimp [d,bits] at cap;omega
  have hpow : 2^k*j<2^(w+k) := by rw [Nat.add_comm,pow_add];exact Nat.mul_lt_mul_of_pos_left hj (Nat.two_pow_pos _)
  have hx : X<2^d := by
    have a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w+k≤w+k+t)
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t≤w+k+t)
    dsimp [X,d,bits];rw [pow_succ];omega
  have pad (v : List Bool) (l : v.length≤D) :
      v++List.replicate (D-v.length) false=toBits D (val v) :=
    RSATDF.InvModP.word_eq (by simp;omega) (RSATDF.InvModP.val_append_rep ..)
  have left := pad (toBits t r) (by simp [lt])
  simp only [length_toBits,ModArith.toBits_lt_val hr] at left
  have right := pad (List.replicate k false++toBits w j) (by simp [lw])
  have zeros : val (List.replicate k false)=0 := by simpa using RSATDF.InvModP.val_append_rep [] k
  simp only [List.length_append,List.length_replicate,length_toBits,RSATDF.Gen.val_append',zeros,zero_add,ModArith.toBits_lt_val hj] at right
  have format : eval id (encodeTuple ws) ws (feed w k t)=toBits D r++toBits D (2^k*j) := by
    simpa [ws,feed,eval,D] using congrArg₂ List.append left right
  have pos : 1<2^d := by dsimp [d,bits];rw [pow_succ];have := Nat.two_pow_pos (w+k+t);omega
  have add := AdditivePad.run_machine (2^d) (by omega) false r (2^k*j) (by dsimp [X] at hx;omega) (by dsimp [X] at hx;omega)
  simp only [AdditivePad.multiplier,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt pos,mul_one,
    Nat.mod_eq_of_lt (show r+2^k*j<2^d from hx)] at add
  have hl : ws.map List.length=sizes w t := by simp [ws,sizes]
  have total := save_run _ _ (addStage d) ws (toBits D X) hl (format ▸ add)
  have lens : (toBits D X::ws).map List.length=D::sizes w t := by simp [hl]
  have routeLaw := route_run _ pack _ lens
  simp [ws,pack,eval_tuple,eval] at routeLaw
  exact (followed _ _ _ _ total).trans ((followed _ _ _ _ routeLaw).trans
    (SAEPTerminalUnblind.output w D n X hn hw (by omega)
      (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) ok u))

set_option maxHeartbeats 1200000 in
theorem uniform : ∃ C e : ℕ,∀ w k t : ℕ,(algorithm w k t).M.cost≤C*(w+k+t+1)^e := by
  let z := fun i : ℕ×ℕ×ℕ => i.1+i.2.1+i.2.2
  have w : Poly z Prod.fst := linear (by intro i;dsimp [z];omega)
  have k : Poly z (fun i => i.2.1) := linear (by intro i;dsimp [z];omega)
  have t : Poly z (fun i => i.2.2) := linear (by intro i;dsimp [z];omega)
  have D : Poly z (fun i => room i.1 i.2.1 i.2.2) := by
    simp only [room,AdditivePad.width,Nat.size_pow,bits];exact ((((w.add k).add t).add (MerkleBounds.const 1)).add (MerkleBounds.const 1)).add (MerkleBounds.const 1)
  have dt : Poly z (fun i => room i.1 i.2.1 i.2.2-i.2.2) := D.of_le (fun _ => Nat.sub_le ..)
  have dw : Poly z (fun i => room i.1 i.2.1 i.2.2-(i.2.1+i.1)) := D.of_le (fun _ => Nat.sub_le ..)
  have a : Poly z (fun i => (addStage (bits i.1 i.2.1 i.2.2)).bound) :=
    (MerkleBounds.const _).mul ((D.add (MerkleBounds.const 1)).pow 4)
  have b : Poly z (fun i => (finish i.1 (room i.1 i.2.1 i.2.2)).bound) := by
    obtain ⟨C,e,h⟩ := SAEPTerminalUnblind.uniform
    exact ((MerkleBounds.const C).mul (((w.add D).add (MerkleBounds.const 1)).pow e)).of_le (fun i => h i.1 _)
  have full : Poly z (fun i => (algorithm i.1 i.2.1 i.2.2).bound) := by
    apply GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ a) (GQCost.sqStage (GQCost.rt _ _ ?_ ?_) b)
    all_goals simp only [sizes,feed,pack,tuple,bytes,width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,List.length_replicate]
    all_goals with_reducible repeat' first | exact w | exact k | exact t | exact D | exact dt | exact dw | apply MerkleBounds.const | apply Poly.add | apply Poly.mul
  obtain ⟨C,e,h⟩ := full
  exact ⟨C,e,fun w k t => (algorithm w k t).cost.trans (h (w,k,t))⟩

def recovery (n k : ℕ) (u v : (ZMod n)ˣ) (r s : ℕ) :=
  let a := (v/u : (ZMod n)ˣ)
  let d := ((a : ZMod n)*r-s)*((2:ZMod n)^k)⁻¹
  SAEPUnsignedDecoder.decoder n (a : ZMod n).val d.val (SAEPTwoBlocks.bound n k)

theorem result_bound (n a b B j : ℕ) (hn : 0<n) (found : SAEPUnsignedDecoder.decoder n a b B=some j) :
    j<B := by
  have eq := SAEPUnsignedDecoder.decode_law n a b B hn
  rw [found] at eq
  have cert := SAEPShortSolver.recover_spec n a b B hn
  rw [←eq] at cert
  have hj : (j:ℤ)≤(B:ℤ)-1 := cert.2.1
  omega

def resultPacket (w t n r u : ℕ) (res : Option ℕ) :=
  encodeTuple [[res.isSome],toBits w n,toBits w u,toBits t r,toBits w (res.getD 0)]

/-- Exact suffix of the bounded terminal decoder on the Euclidean return
value, including predictor replies longer than the hidden low block. -/
theorem decoded (w k t n : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (u v : (ZMod n)ˣ)
    (r s : ROM.Word) (hr : r.length≤t) :
    let R := SAEPPlusRSA.number r
    let S := SAEPPlusRSA.number s
    (algorithm w k t).M.run (resultPacket w t n R (u:ZMod n).val (recovery n k u v R S)) =
      PMF.pure (SAEPDriverTransfer.decoded w n k u v R S) := by
  intro R S
  have hR : R<2^t := (val_lt r.reverse).trans_le (Nat.pow_le_pow_right (by decide) (by simpa using hr))
  let res := recovery n k u v R S
  change (algorithm w k t).M.run (resultPacket w t n R (u:ZMod n).val res)=
    PMF.pure (SAEPInstanceTransfer.output w (res.map _))
  cases eq : res with
  | none => exact output w k t n R 0 hn hw hR (Nat.two_pow_pos _) false u
  | some j =>
    have bound := result_bound _ _ _ _ j (by omega : 0<n) eq
    have lim : SAEPTwoBlocks.bound n k≤n := by
      unfold SAEPTwoBlocks.bound
      have := Nat.div_le_self (n-1) (2^k);omega
    simpa [resultPacket,SAEPInstanceTransfer.output,RSATDF.MachCommon.natWord_eq_toBits] using output w k t n R j hn hw hR ((bound.trans_le lim).trans hw) true u
end Foundations.SAEPTerminalNumerator
