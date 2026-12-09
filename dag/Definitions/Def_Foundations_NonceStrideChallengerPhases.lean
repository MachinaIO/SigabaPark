import Definitions.Def_Foundations_NonceStrideChallengerTape

namespace Foundations.NonceStrideChallengerPhases
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open ElGamalM EtMM EtMR CTRR NonceStrideChallengerTape

noncomputable def machine (n v L m : ℕ) :=
  let p := params v L m
  ((CTRR.mT p).seq (liftOps (ops' := 1) (viewPhase Mc0 (init n v L m)))).seq
    ((repM (roundM p n m) mN L).seq (liftOps (ops' := 1) (viewPhase Mc0 last)))

noncomputable def clock (n v L m : ℕ) :=
  let p := params v L m
  (takeTime (Lq p.msgLens) + (init n v L m).timeBoundT (ℓg p n m)) +
    ((L*tR p n m + tN p n m) + last.timeBoundT (ℓg p n m))

noncomputable def program (n v L m : ℕ) (s : Store (nT Mc0)) : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Store (nT Mc0)) :=
  let p := params v L m
  ((pure (Function.update s (eT Mc0 tOut) ((s (eT Mc0 tIn)).take (Lq p.msgLens+1)))) >>=
    vF (init n v L m)) >>= fun s' =>
    repF (roundF p n m) (vF (Prog.nop (2:Fin 42))) L s' >>= vF last

private theorem supp_rounds (p : Cipher.Params) (n m : ℕ) :
    ∀ (k : ℕ) (s : Store (nT Mc0)), PR p n m s → ∀ a,
      Supp (repF (roundF p n m) (vF (Prog.nop (2 : Fin 42))) k s) a → PR p n m a
  | 0, _, hs, _, ha => CTRR.tNop p n m hs ha
  | k+1, _, hs, a, ha => by
    obtain ⟨u,h₁,h₂⟩ := MRoutine.supp_bind ha
    exact supp_rounds p n m k u (CTRR.supp_round p n m hs h₁) a h₂

theorem phases (n v L m : ℕ) (hcap : 2^v*L≤2^n) : SRuns (machine n v L m) (clock n v L m) CTRR.P0 (program n v L m) := by
  let p := params v L m
  have hi := ((srunsView Mc0 _ (wf_of_lf _ (flags n v L m).1) (ℓg p n m)).lift (ops' := 1)).mono le_rfl
    (P' := CTRR.P1 p) (by rintro s ⟨q,rfl⟩;rw [G_comp];exact fits_W1 p n m q)
  have hf := ((srunsView Mc0 _ (wf_of_lf _ last_flags.1) (ℓg p n m)).lift (ops' := 1)).mono le_rfl
    (P' := PR p n m) (by rintro s ⟨q,msg,rem,x,j,pad,h,rfl⟩;rw [G_comp];exact fits_VR p n m j h)
  have left := ((CTRR.srT p).seq hi (fun _ hs _ ha => CTRR.tT p hs ha))
  have right := ((srRounds p n m L).seq hf (fun s hs a ha => supp_rounds p n m L s hs a ha))
  apply left.seq right
  intro s hs a ha
  obtain ⟨s',h1,h2⟩ := MRoutine.supp_bind ha
  obtain ⟨q,rfl⟩ := CTRR.tT p hs h1
  rw [supp_view _ (flags ..).2 h2,init_run n v L m hcap q]
  exact ⟨q,_,_,_,0,[],⟨by simp [dummy,p,params,maxL],by simp [NonceStrideMultiply.base,SigabaNeo.Lattices.Algo.length_toBits],
    ⟨L,by simp [dummy]⟩,by simp⟩,rfl⟩

noncomputable def pad (n v L : ℕ) (g : List Bool → PMF (List Bool)) (q : List Bool) :=
  CTR.padW n g (NonceStrideMultiply.base n L (q.take v)) 0 L

theorem law (n v L m : ℕ) (hcap : 2^v*L≤2^n) (hm : 0 < m) (g : List Bool → PMF (List Bool))
    (hg : PRFMAC.DetFun n m g) (q : List Bool) (u : Unit) :
    ProbOracleComp.runWith (PRF.evalOracle n g) (program n v L m (G Mc0 q (lv [] [true]))) u =
      (pad n v L g q).map (fun w => (G Mc0 q (lv w [true]),u)) := by
  let p := params v L m
  rw [program,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.pure_bind]
  dsimp only
  rw [eT_out,eT_in,G_zero,update_G,runWith_vF _ _ (flags ..).2]
  change (PMF.pure (G Mc0 q ((init n v L m).run (CTRR.W1 p q)),u)).bind _=_
  rw [init_run _ _ _ _ hcap,PMF.pure_bind]
  dsimp only
  rw [ProbOracleComp.runWith_bind,law_rounds _ _ _ g hg q _ _ L L _ 0 [] le_rfl (by simp [dummy]) (by omega),PMF.bind_map]
  unfold pad
  rw [←PMF.bind_pure_comp]
  apply congrArg _
  funext w
  simp [Function.comp_def,runWith_vF _ _ last_flags.2,last_run]

end Foundations.NonceStrideChallengerPhases
