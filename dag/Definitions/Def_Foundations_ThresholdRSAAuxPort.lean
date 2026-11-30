import Definitions.Def_Foundations_ThresholdRSAAllReplies
import Definitions.Def_Foundations_ThresholdRSAIntervalTape
import Definitions.Def_Foundations_SigmaShares

/-! Concrete randomized auxiliary encryption handler for Exercise 22.9.
The message is one bit. The symmetric body xors it with the low bit of
the locally sampled RSA preimage. The port outputs the RSA ciphertext,
the encrypted bit and all six simulated shares, including on nonunits. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Foundations.ThresholdRSAAuxPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot
open PrimeShamirWords (dealer Form)
variable {n : ℕ} [NeZero n]

def row (n : ℕ) : Form n 1 := (0,fun _ => 1)
noncomputable def draw (n w b : ℕ) [NeZero n] : Stage :=
  ⟨dealer (w+1) b [row n],1000000000000000000*(w+1+PrimeShamirTape.work (w+1) ((w+1)+b*1) 1 (b*1)+10)^3,
    PrimeShamirWords.dealer_cost ..⟩
def setupWidths (e : ℕ) := [1,e,1,e,1]
def setupWords (e : ℕ) (k : ℤ × ℤ) (m : Bool) :=
  [[decide (k.1<0)],toBits e k.1.natAbs,[decide (k.2<0)],toBits e k.2.natAbs,[m]]
def powArg (rp : RSA.Params) (w n : ℕ) := tuple [.literal (toBits w n),.literal (toBits w 1),.take w (.reg 0),
  .literal (toBits rp.e.size rp.e)]
noncomputable def rsa (w e : ℕ) : Stage := ShamirRoot.seq
  ⟨AccumulatorPower.machine w e,RSATDF.FSI.costF*(w+e+1)^4,AccumulatorPower.cost ..⟩ (unbox w)
def shareArg (w n : ℕ) := tuple [.literal (toBits w n),.reg 0,.reg 2,.reg 3,.reg 4,.reg 5,.take w (.reg 1)]
def maskArg := tuple [.literal [],.take 1 (.reg 2),.reg 7]
noncomputable def finish (rp : RSA.Params) (n e : ℕ) (i : Fin 3) :=
  let w := 2*rp.primeBits
  let ks := (w+1)::setupWidths e
  let z := bytes (List.replicate 6 w)
  ShamirRoot.seq (save ks (powArg rp w n) (rsa w rp.e.size)) (ShamirRoot.seq
    (save (w::ks) (shareArg w n) (ThresholdRSAAllReplies.algorithm rp e i)) (ShamirRoot.seq
    (save (z::w::ks) maskArg (SigmaShares.xorStage 1))
    (route (1::z::w::ks) (tuple [.reg 2,.reg 0,.reg 1]))))

noncomputable def answer (rp : RSA.Params) (i : Fin 3) (k : ℤ × ℤ) (m : Bool) (x : ZMod n) :=
  let w := 2*rp.primeBits
  let c := x^rp.e
  encodeTuple [toBits w c.val,OTP.xorWord (toBits 1 x.val) [m],
    ThresholdRSAAllReplies.result w (ThresholdRSAThreeResidues.simulateAll i k c x)]

theorem after_draw (rp : RSA.Params) (e : ℕ) (i : Fin 3) (k : ℤ × ℤ) (m : Bool) (x : ZMod n)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : k.1.natAbs<2^e ∧ k.2.natAbs<2^e) :
    let w := 2*rp.primeBits
    (finish rp n e i).M.run (encodeTuple (toBits (w+1) x.val::setupWords e k m))=PMF.pure (answer rp i k m x) := by
  intro w
  let ws := toBits (w+1) x.val :: setupWords e k m
  let c := x^rp.e
  let cw := toBits w c.val
  let sh := ThresholdRSAAllReplies.result w (ThresholdRSAThreeResidues.simulateAll i k c x)
  let pad := OTP.xorWord (toBits 1 x.val) [m]
  let ks := (w+1)::setupWidths e
  let z := bytes (List.replicate 6 w)
  have l : ws.map List.length=ks := by simp [ws,ks,setupWidths,setupWords]
  have l' : (cw::ws).map List.length=w::ks := by simp [cw,l]
  have ls : sh.length=z := by
    rw [show sh=ThresholdRSAAllReplies.result w _ from rfl,ThresholdRSAAllReplies.result,enc_len]
    simp [z,ThresholdRSAReplies.jobs,ThresholdRSAUnitTape.word,List.replicate_succ]
  have l'' : (sh::cw::ws).map List.length=z::w::ks := by simp [ls,l']
  have xp := AccumulatorPower.run_machine w rp.e.size n 1 x.val rp.e hw hn x.val_lt (Nat.lt_size_self _)
  have num : c.val=x.val^rp.e%n := by rw [← ZMod.val_natCast n,Nat.cast_pow,ZMod.natCast_zmod_val]
  have argEq : eval id (encodeTuple ws) ws (powArg rp w n)=AccumulatorPower.input w rp.e.size n 1 x.val rp.e := by
    simp [powArg,ws,eval,AccumulatorPower.input,ModArith.take_toBits _ _ _ (by omega : w≤w+1)]
  have powLaw : (rsa w rp.e.size).M.run (eval id (encodeTuple ws) ws (powArg rp w n))=PMF.pure cw := by
    rw [argEq,rsa,followed _ _ _ _ xp,one_mul,← num]
    exact AccumulatorBinding.unbox_run ..
  have ha := save_run _ _ _ _ _ l powLaw
  have hb := ThresholdRSAAllReplies.run rp e i k x hw hn he hk
  have sarg : eval id (encodeTuple (cw::ws)) (cw::ws) (shareArg w n) =
      encodeTuple (ThresholdRSAAllReplies.raw w e c x k) := by
    simp [shareArg,eval,cw,ws,setupWords,ThresholdRSAAllReplies.raw,ModArith.take_toBits _ _ _ (by omega : w≤w+1)]
  have scmp : (ThresholdRSAAllReplies.algorithm rp e i).M.run _ = PMF.pure sh := sarg.symm ▸ (show (ThresholdRSAAllReplies.algorithm rp e i).M.run (encodeTuple (ThresholdRSAAllReplies.raw w e c x k))=PMF.pure sh from hb)
  have sb := save_run _ _ _ _ sh l' scmp
  have ma : eval id (encodeTuple (sh::cw::ws)) (sh::cw::ws) maskArg = encodeTuple [[],toBits 1 x.val,[m]] := by
    simp [maskArg,eval,ws,setupWords,ModArith.take_toBits _ _ _ (by omega : 1≤w+1)]
  have hm := SigmaShares.xor_run 1 (toBits 1 x.val) [m] (length_toBits ..) rfl
  rw [← ma] at hm
  have sc := save_run _ _ _ _ pad l'' hm
  change (finish rp n e i).M.run (encodeTuple ws)=_
  rw [finish,followed _ _ _ _ ha,followed _ _ _ _ sb,followed _ _ _ _ sc]
  exact route_run _ _ _ (by simp [pad,l'',w,z,ks])

noncomputable def machine (rp : RSA.Params) (n b e : ℕ) [NeZero n] (i : Fin 3) :=
  let w := 2*rp.primeBits
  ShamirRoot.seq (save (setupWidths e) (.literal (toBits (w+1) 0)) (draw n w b)) (finish rp n e i)

theorem sequence {α : Type} (A B : Stage) (input : List Bool) (μ : PMF α) (first last : α → List Bool)
    (h : A.M.run input=μ.map first) (g : ∀ a, B.M.run (first a)=PMF.pure (last a)) :
    (ShamirRoot.seq A B).M.run input=μ.map last := by
  rw [ShamirRoot.seq,Machine.run_andThenLin,h,PMF.bind_map,← PMF.bind_pure_comp]
  exact congrArg (PMF.bind μ) (funext g)

theorem sample (rp : RSA.Params) (b e : ℕ) (i : Fin 3) (k : ℤ × ℤ) (m : Bool)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : k.1.natAbs<2^e ∧ k.2.natAbs<2^e) :
    (machine rp n b e i).M.run (encodeTuple (setupWords e k m)) =
      (LinearSigma.draws n b 1).map (fun v => answer rp i k m (v 0)) := by
  let w := 2*rp.primeBits
  let ws := setupWords e k m
  let lit := toBits (w+1) 0
  let arg := Expr.literal lit
  let ks := setupWidths e
  have len : ws.map List.length=ks := by simp [ws,ks,setupWords,setupWidths]
  have hr := route_run ks (.cat (.framed arg) .input) ws len
  simp only [arg,eval,List.map_id_fun,id_eq,frame_id,← encodeTuple_cons] at hr
  have hl : (encodeTuple (lit::ws)).length ≤ width (bytes ks) ks (.cat (.framed arg) .input) := by
    simp [width,enc_len,ks,len,arg,lit,bytes,setupWidths];omega
  have d := PrimeShamirWords.deal (q:=n) (w:=w+1) (by rw [pow_succ];change n<2^w at hw;omega)
    b [row n] lit (length_toBits ..)
  have dr : (draw n w b).M.run lit = (LinearSigma.draws n b 1).map (fun v => toBits (w+1) (v 0).val) := by
    change (dealer (w+1) b [row n]).run lit=_
    rw [d]
    apply congrArg (fun f => (LinearSigma.draws n b 1).map f)
    funext v
    simp [PrimeShamirWords.output,PrimeShamirWords.eval,row,Fin.sum_univ_one]
  have saved : (save ks arg (draw n w b)).M.run (encodeTuple ws) =
      (LinearSigma.draws n b 1).map (fun v => encodeTuple (toBits (w+1) (v 0).val::ws)) := by
    rw [save,followed _ _ _ _ hr,first,SchnorrM.SchnorrImpl.frame_append lit ws,Carry.run_onFirst _ _ _ _ (by
      simpa [SchnorrM.SchnorrImpl.frame_append] using hl),dr,PMF.map_comp]
    rfl
  exact sequence (save ks arg (draw n w b)) (finish rp n e i) (encodeTuple ws) (LinearSigma.draws n b 1)
    (fun v => encodeTuple (toBits (w+1) (v 0).val::ws)) (fun v => answer rp i k m (v 0))
    saved (fun v => after_draw rp e i k m (v 0) hw hn he hk)

end Foundations.ThresholdRSAAuxPort
