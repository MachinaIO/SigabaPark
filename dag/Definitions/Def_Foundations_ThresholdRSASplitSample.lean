import Definitions.Def_Foundations_ThresholdRSASplitPayload

/-! Bounded local sampling for the two-server RSA auxiliary port. Both the
header and any randomized body encryption use the same sampled residue. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Foundations.ThresholdRSASplitSample
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open Cslib.Probability Cslib.Probability.PMF RSAHashStages RSAHashWires ShamirRoot
open ThresholdRSASplitPayload ThresholdRSASplitHeader
open ThresholdRSAAuxPort (draw row)
open PrimeShamirWords (dealer)
open scoped ENNReal
variable {n : ℕ} [NeZero n]
def input (e : ℕ) (z : ℤ) (m : Word) := [[decide (z<0)],toBits e z.natAbs,m]
noncomputable def service (rp : RSA.Params) (n b e L : ℕ) [NeZero n] (i : Fin 2) (F : Machine) :=
  let w := 2*rp.primeBits
  ShamirRoot.seq (save [1,e,L] (.literal (toBits (w+1) 0)) (draw n w b)) (payload rp n e L i F)

noncomputable def answer (rp : RSA.Params) (d : ℕ) (u : ℤ) (m : Word) (F : Machine) (x : ZMod n) :=
  let w := 2*rp.primeBits
  (F.run (encodeTuple [toBits w x.val,m])).map (fun ct => out ct (header w u d (x^rp.e)))

private theorem chain {α : Type} (A B : Stage) (x : Word) (μ : PMF α) (first : α → Word) (last : α → PMF Word)
    (ha : A.M.run x=μ.map first) (hb : ∀ a,B.M.run (first a)=last a) :
    (ShamirRoot.seq A B).M.run x=μ.bind last := by
  rw [ShamirRoot.seq,Machine.run_andThenLin,ha,PMF.bind_map]
  exact congrArg (PMF.bind μ) (funext hb)

theorem sample (rp : RSA.Params) (b d e L : ℕ) (i : Fin 2) (u : ℤ) (m : Word) (F : Machine)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hm : m.length=L)
    (hk : (ThresholdRSATwoFull.key d u i).natAbs<2^e) (key : ∀ y : ZMod n,(y^rp.e)^d=y) :
    (service rp n b e L i F).M.run (encodeTuple (input e (ThresholdRSATwoFull.key d u i) m))=
      (LinearSigma.draws n b 1).bind (fun v => answer rp d u m F (v 0)) := by
  let w := 2*rp.primeBits
  let ws := input e (ThresholdRSATwoFull.key d u i) m
  let lit := toBits (w+1) 0
  let arg := Expr.literal lit
  let ks := [1,e,L]
  have len : ws.map List.length=ks := by simp [ws,input,ks,hm]
  have hr := route_run ks (.cat (.framed arg) .input) ws len
  simp only [arg,eval,List.map_id_fun,id_eq,frame_id,← encodeTuple_cons] at hr
  have hl : (encodeTuple (lit::ws)).length ≤ width (bytes ks) ks (.cat (.framed arg) .input) := by
    simp [width,enc_len,ks,len,arg,lit,bytes];omega
  have dealerLaw := PrimeShamirWords.deal (q:=n) (w:=w+1) (by rw [pow_succ];change n<2^w at hw;omega)
    b [row n] lit (length_toBits ..)
  have dr : (draw n w b).M.run lit = (LinearSigma.draws n b 1).map (fun v => toBits (w+1) (v 0).val) := by
    change (dealer (w+1) b [row n]).run lit=_
    rw [dealerLaw]
    apply congrArg (fun f => (LinearSigma.draws n b 1).map f)
    funext v
    simp [PrimeShamirWords.output,PrimeShamirWords.eval,row,Fin.sum_univ_one]
  have saved : (save ks arg (draw n w b)).M.run (encodeTuple ws) =
      (LinearSigma.draws n b 1).map (fun v => encodeTuple (toBits (w+1) (v 0).val::ws)) := by
    rw [save,followed _ _ _ _ hr,first,SchnorrM.SchnorrImpl.frame_append lit ws,Carry.run_onFirst _ _ _ _ (by
      simpa [SchnorrM.SchnorrImpl.frame_append] using hl),dr,PMF.map_comp]
    rfl
  apply chain (save ks arg (draw n w b)) (payload rp n e L i F) (encodeTuple ws)
    (LinearSigma.draws n b 1) (fun v => encodeTuple (toBits (w+1) (v 0).val::ws)) _ saved
  intro v
  have hh := conditional rp d e L i u m (v 0) F hw hn he hm hk key
  simpa only [ws,input,packet,w,answer] using hh

theorem uniform_residue (rp : RSA.Params) (b d e L : ℕ) (i : Fin 2) (u : ℤ) (m : Word) (F : Machine)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hm : m.length=L)
    (hk : (ThresholdRSATwoFull.key d u i).natAbs<2^e) (key : ∀ y : ZMod n,(y^rp.e)^d=y) :
    CloseTo ((service rp n b e L i F).M.run (encodeTuple (input e (ThresholdRSATwoFull.key d u i) m)))
      ((uniformOfFintype (Fin 1 → ZMod n)).bind (fun v => answer rp d u m F (v 0))) ((n:ℝ≥0∞)/2^b) := by
  rw [sample rp b d e L i u m F hw hn he hm hk key]
  simpa using (ThresholdRSAIntervalTape.residues_close (m:=n) b 1).bind_left (fun v => answer rp d u m F (v 0))
end Foundations.ThresholdRSASplitSample
