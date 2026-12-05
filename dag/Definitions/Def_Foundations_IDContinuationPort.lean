import Definitions.Def_Foundations_IDContinuationRun
/-! # Conditional stateful forwarding followed by unconditional adversary resumption -/
namespace Foundations.IDContinuationPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing EtMR ElGamalM MRoutine CSM.QueryPhase
open IDContinuationTapes (W snapshot)
noncomputable def phase {ops : ℕ} (M P : Machine) (pad : P.tapes≤M.tapes) (op : Fin ops) (B lim : ℕ) :=
  (IDOptionalPort.routed M op lim).seq (IDContinuationRun.phase ops M P pad B)
def clock (P : Machine) (B lim : ℕ) := IDOptionalPort.ticks B lim+IDContinuationRun.clock P B
noncomputable def law {ops : ℕ} (M P : Machine) (op : Fin ops) (lim : ℕ) (q st : W) :
    Option W → Call (ops:=ops) (n:=nT M)
  | none => IDContinuationRun.law M P q st []
  | some w => ProbOracleComp.query (op,w) >>= fun r => IDContinuationRun.law M P q st (r.take lim)
theorem execute {ops : ℕ} (M P : Machine) (pad : P.tapes≤M.tapes) (op : Fin ops) (B lim : ℕ) (q st : W)
    (req : Option W) (hs : (encodeTuple [q,st]).length≤B) (hd : (IDRequestRoute.optionWord req).length≤B)
    (ha : (IDOptionalPort.port lim req).length≤B) (hr : lim≤B)
    (full : ∀ r : W,r.length≤lim → (IDContinuationRun.packed q st r).length≤B) (time : P.time≤B) :
    At (phase M P pad op B lim) (clock P B lim) (G M q (IDDispatchCall.loaded (GGMRoutine.vA q st) req)) (law M P op lim q st req) := by
  let u := IDDispatchCall.loaded (GGMRoutine.vA q st) req
  have fit : Fits u (fun _ => B) := fits_upd (fits_upd (fits_upd (fits_lv (by simp) (by simp)) 40 hs) 41 hd) 36 hd
  have first := IDOptionalPort.routed_executes M op lim B q u req (by simp [u,IDDispatchCall.loaded]) fit
    (by simp [u,IDDispatchCall.loaded,GGMRoutine.vA,lv]) (by simp [u,IDDispatchCall.loaded,GGMRoutine.vA,lv])
  cases req with
  | none =>
    apply thenPure first
    have back := IDContinuationRun.execution ops M P pad B q st [] [] [] hs (by simp) (by simp) (by simp) (full [] (by simp)) time
    have uv : u=snapshot q st [] [] [] := by
      unfold u IDDispatchCall.loaded snapshot
      rw [show IDRequestRoute.optionWord none=[] from rfl]
      apply (Function.update_eq_self 37 _).symm
    rw [uv];exact back
  | some w =>
    let d := IDRequestRoute.optionWord (some w)
    let t := IDOptionalPort.port lim (some w)
    let get := fun r : W => G M q (snapshot q st d t (r.take lim))
    have start : At (IDOptionalPort.routed M op lim) (IDOptionalPort.ticks B lim) (G M q u)
      (get <$> ProbOracleComp.query (op,w)) := by
      simpa only [u,IDOptionalPort.effect,IDDispatchCall.loaded,Function.update_idem,get,snapshot,d,t] using first
    let endP := fun v : Store (nT M) => IDContinuationRun.law (ops:=ops) M P q st (v (eW M 37))
    have run := thenReply op w get endP start (m':=IDContinuationRun.phase ops M P pad B) (by
      intro r
      have clip := List.length_take_le lim r
      have back := IDContinuationRun.execution ops M P pad B q st d t (r.take lim) hs hd ha (clip.trans hr) (full _ clip) time
      simpa only [endP,get,G_eW,snapshot,Function.update_self] using back)
    simpa only [u,phase,clock,law,endP,get,G_eW,snapshot,Function.update_self] using run
end Foundations.IDContinuationPort
