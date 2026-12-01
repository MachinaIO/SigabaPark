import Definitions.Def_Foundations_IDReturnFrames
/-! # Running the local continuation after a forwarded or locally answered request -/
namespace Foundations.IDContinuationRun
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing EtMR ElGamalM MRoutine CSM.QueryPhase
open IDContinuationTapes (W snapshot collect)
noncomputable def phase (ops : ℕ) (M P : Machine) (pad : P.tapes≤M.tapes) (B : ℕ) :=
  (view ops M (collect B)).seq ((work ops M P pad).seq (view ops M (IDReturnFrames.unpack B)))
def clock (P : Machine) (B : ℕ) := timeBoundT (collect B) (fun _ => B)+
  (machTime P+timeBoundT (IDReturnFrames.unpack B) (fun _ => B))
def packed (q st reply : W) := encodeTuple [encodeTuple [q,st],reply]
noncomputable def law {ops : ℕ} (M P : Machine) (q st reply : W) : Call (ops:=ops) (n:=nT M) :=
  (fun w => G M q (lv (IDReturnFrames.response w) (IDReturnFrames.saved w))) <$>
    ProbOracleComp.sample (PKE.HybridRelay.drawLocal P (packed q st reply))
theorem execution (ops : ℕ) (M P : Machine) (pad : P.tapes≤M.tapes) (B : ℕ) (q st d stage reply : W)
    (hs : (encodeTuple [q,st]).length≤B) (hd : d.length≤B) (ha : stage.length≤B) (hr : reply.length≤B)
    (full : (packed q st reply).length≤B) (time : P.time≤B) :
    At (phase ops M P pad B) (clock P B) (G M q (snapshot q st d stage reply)) (law M P q st reply) := by
  have pre := at_view ops M (collect B) (IDContinuationTapes.shape B).1 (IDContinuationTapes.shape B).2 B q _
    (IDContinuationTapes.fits B q st d stage reply hs hd ha hr)
  rw [IDContinuationTapes.collect_run _ _ _ _ _ _ hs hr] at pre
  apply thenPure pre
  let v := GGMRoutine.vA (encodeTuple [q,st]) reply
  have work := at_work ops M P pad q v (by simp [v,GGMRoutine.vA,lv])
  have field : v 40=packed q st reply := by simp [v,GGMRoutine.vA,packed]
  rw [field] at work
  let dP := PKE.HybridRelay.drawLocal P (packed q st reply)
  let g := fun z : Store (nT M) => (pure (G M q (lv (IDReturnFrames.response (z (eW M 41)))
    (IDReturnFrames.saved (z (eW M 41))))) : Call (ops:=ops))
  have result := thenSample dP (fun w => G M q (Function.update v 41 w)) g work (m':=view ops M (IDReturnFrames.unpack B)) (by
    intro w hw
    have len := (length_le_time_of_mem P _ w hw).trans time
    have fitv : Fits v (fun _ => B) := fits_upd (fits_lv (by simp) (by simp)) 40 full
    have endP := at_view ops M (IDReturnFrames.unpack B) (IDReturnFrames.shape B).1 (IDReturnFrames.shape B).2 B q
      (Function.update v 41 w) (fits_upd fitv 41 len)
    rw [show (IDReturnFrames.unpack B).run (Function.update v 41 w)=_ from IDReturnFrames.unpack_run B _ _ _ len] at endP
    simpa only [g,G_eW,Function.update_self] using endP)
  simpa only [law,g,dP,G_eW,Function.update_self,bind_pure_comp] using result
end Foundations.IDContinuationRun
