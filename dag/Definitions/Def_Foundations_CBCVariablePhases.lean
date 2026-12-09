import Definitions.Def_Foundations_CBCVariableGate

/-! # Clocked CBC tag forwarding routine with zero IV and arbitrary aligned lengths up to the block cap -/
namespace Foundations.CBCVariablePhases
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open ElGamalM EtMM EtMR CTRR
open CBCOracleTagTape (W last start reject)
open CBCVariableGate (init)
def params (n L : ℕ) : Cipher.Params := ⟨0,0,{n*L}⟩
noncomputable def machine (n L : ℕ) :=
  let p := params n L
  ((CTRR.mT p).seq (liftOps (ops' := 1) (viewPhase Mc0 (init n (n*L))))).seq
    ((repM (CBCR.roundM p n) mN L).seq (liftOps (ops' := 1) (viewPhase Mc0 last)))

noncomputable def clock (n L : ℕ) :=
  let p := params n L
  (takeTime (Lq p.msgLens) + (init n (n*L)).timeBoundT (ℓg p n n)) +
    ((L*CBCR.tR p n + tN p n n) + last.timeBoundT (ℓg p n n))

noncomputable def prog (n L : ℕ) (s : Store (nT Mc0)) : ProbOracleComp (fun _ : Fin 1 × W => W) (Store (nT Mc0)) :=
  let p := params n L
  ((pure (Function.update s (eT Mc0 tOut) ((s (eT Mc0 tIn)).take (Lq p.msgLens+1)))) >>=
    vF (init n (n*L))) >>= fun s' =>
    repF (CBCR.roundF p n) (vF (Prog.nop (2:Fin 42))) L s' >>= vF last

theorem len_bound (n L : ℕ) : n*L ≤ maxL (params n L).msgLens := by simp [maxL,params]

theorem phases (n L : ℕ) : SRuns (machine n L) (clock n L) CTRR.P0 (prog n L) := by
  let p := params n L
  have hi := ((srunsView Mc0 _ (wf_of_lf _ (CBCVariableGate.flags n (n*L)).1) (ℓg p n n)).lift (ops' := 1)).mono le_rfl
    (P' := CTRR.P1 p) (by rintro s ⟨q,rfl⟩;rw [G_comp];exact fits_W1 p n n q)
  have hf := ((srunsView Mc0 _ (wf_of_lf _ CBCOracleTagTape.last_flags.1) (ℓg p n n)).lift (ops' := 1)).mono le_rfl
    (P' := CBCR.PR p n) (by rintro s ⟨q,msg,rem,c,pad,h,rfl⟩;rw [G_comp];exact CBCR.fits_VR p n h)
  have left := (CTRR.srT p).seq hi (fun _ hs _ ha => CTRR.tT p hs ha)
  have right := (CBCR.srRounds p n L).seq hf (fun s hs a ha => CBCR.supp_rounds p n L s hs a ha)
  apply left.seq right
  intro s hs a ha
  obtain ⟨s',h1,h2⟩ := MRoutine.supp_bind ha
  obtain ⟨q,rfl⟩ := CTRR.tT p hs h1
  rw [supp_view _ (CBCVariableGate.flags ..).2 h2,CBCVariableGate.run_init _ _ _ _ ((len_bound n L).trans (maxL_le_Lq p))]
  split
  · next h => exact ⟨q,q,q,List.replicate n false,[],⟨h.1.trans (len_bound n L),by simp,by obtain ⟨j,hj⟩ := h.2;exact ⟨j,hj.trans (Nat.mul_comm ..)⟩,by simp⟩,rfl⟩
  · exact ⟨q,[],[],[],[],⟨by simp,by simp,⟨0,by simp⟩,by simp⟩,rfl⟩

end Foundations.CBCVariablePhases
