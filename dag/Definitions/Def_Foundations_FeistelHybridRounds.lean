import Definitions.Def_Foundations_CBC_RedLaw
import Definitions.Def_Foundations_FeistelNativeGame

/-! Three individually addressable Feistel round oracles on a native tape.
Each round has a fixed public channel and a clock independent of the oracle. -/
namespace Foundations.FeistelHybridRounds
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM EtMM EtMR CTRR
abbrev W := List Bool
abbrev S := Store (nT Mc0)
abbrev Comp := ProbOracleComp (fun _ : Fin 3 × W => W)
def params (n : ℕ) : Cipher.Params := ⟨0,0,{n}⟩
def state (l r : W) := CBCR.VR l r [] []
def ready (n : ℕ) (s : S) := ∃ q l r : W,l.length=n ∧ r.length=n ∧ s=G Mc0 q (state l r)
def prepared (n : ℕ) (s : S) := ∃ q l r : W,l.length=n ∧ r.length=n ∧ s=G Mc0 q (CBCR.VP n l r [] [])
def answered (n : ℕ) (s : S) := ∃ q l r w : W,l.length=n ∧ r.length=n ∧ w.length≤n ∧
  s=G Mc0 q (Function.update (CBCR.VP n l r [] []) 37 w)

private theorem inv (n : ℕ) (l r : W) (hl : l.length=n) (hr : r.length=n) :
    CBCR.InvR (params n) n l r [] [] :=
  ⟨by simp [hl,maxL,params],by simp,⟨1,by simp [hr]⟩,by simp [hl,hr]⟩
private theorem xor_nil (w : W) : OTP.xorWord w []=w := by induction w <;> simp_all
private theorem raw (n : ℕ) (r : W) (hr : r.length=n) : CBCR.qW n r []=r := by
  simp [CBCR.qW,xor_nil,List.take_of_length_le hr.le]

def post : Prog 42 := .prim (.carry OTP.xorOp 30 37) ⨾ .prim (.copy 3 30) ⨾
  .prim (.copy 30 31) ⨾ .prim (.copy 31 3) ⨾ keepP [2,30,31]
theorem flags : post.LoopFree ∧ post.CoinFree :=
  ⟨⟨trivial,trivial,trivial,trivial,lf_keepP ..⟩,cf_keepP ..⟩
theorem post_run (n : ℕ) (l r w : W) :
    post.run (Function.update (CBCR.VP n l r [] []) 37 w) = state r (OTP.xorWord l w) := by
  funext i
  simp only [post,run_seq,run_prim,Prim.apply,run_keepP,state,CBCR.VR_apply]
  split_ifs <;> simp_all [Function.update_apply,CBCR.VP,CBCR.VR_apply,OTP.xorWord]

noncomputable def view (P : Prog 42) (s : S) : Comp S :=
  ProbOracleComp.sample ((embedF (eW Mc0) s) <$> Prog.denote P (fun i => s (eW Mc0 i)))
noncomputable def query (j : Fin 3) (n : ℕ) (s : S) : Comp S :=
  (fun w : W => Function.update s (eQ Mc0 tOut) (w.take n)) <$> ProbOracleComp.query (j,s (eW Mc0 31))
noncomputable def code (n : ℕ) := CBCR.prepP n (CTRR.Nc (params n) n n)
noncomputable def phase (j : Fin 3) (n : ℕ) :=
  ((liftOps (ops' := 3) (viewPhase Mc0 (code n))).seq (queryPhase j (eQ Mc0))).seq
    (liftOps (ops' := 3) (viewPhase Mc0 post))
noncomputable def program (j : Fin 3) (n : ℕ) (s : S) : Comp S :=
  (view (code n) s >>= query j n) >>= view post
noncomputable def clock (n : ℕ) :=
  CBCR.tP (params n) n + queryTime n n + post.timeBoundT (ℓg (params n) n n)
private theorem pre (n : ℕ) (hn : 0<n) (l r : W) (hr : r.length=n) :
    (code n).run (state l r)=CBCR.VP n l r [] [] :=
  CBCR.run_prepP_cons n _ _ _ _ _ (by intro h;rw [h] at hr;simp at hr;omega)
    (by have := CTRR.Nc_ge (params n) n n;omega)

theorem sr (j : Fin 3) (n : ℕ) (hn : 0<n) :
    SRuns (phase j n) (clock n) (ready n) (program j n) := by
  let p := params n
  have h₁ := ((srunsView Mc0 (code n) (wf_of_lf _ (CBCR.lf_prepP ..)) (ℓg p n n)).lift (ops' := 3)).mono le_rfl
    (P' := ready n) (by rintro s ⟨q,l,r,hl,hr,rfl⟩;rw [G_comp];exact CBCR.fits_VR p n (inv n l r hl hr))
  have h₂ := (srunsQuery j (eQ Mc0) n n (fun s => s (eW Mc0 31))).mono le_rfl (P' := prepared n) (by
    rintro s ⟨q,l,r,hl,hr,rfl⟩
    simp [eQ_in,eQ_out,eQ_2,G_eW,CBCR.VP,CBCR.VR_apply,raw n r hr,hr])
  have h₃ := ((srunsView Mc0 post (wf_of_lf _ flags.1) (ℓg p n n)).lift (ops' := 3)).mono le_rfl
    (P' := answered n) (by rintro s ⟨q,l,r,w,hl,hr,hw,rfl⟩;rw [G_comp];exact CBCR.fits_VQ p n (inv n l r hl hr) hw)
  have left := h₁.seq h₂ (fun s hs a ha => by
    obtain ⟨q,l,r,hl,hr,rfl⟩ := hs
    exact ⟨q,l,r,hl,hr,(supp_view _ (CBCR.cf_prepP ..) ha).trans (congrArg (G Mc0 q) (pre n hn l r hr))⟩)
  apply left.seq h₃
  intro s hs a ha
  obtain ⟨q,l,r,hl,hr,rfl⟩ := hs
  obtain ⟨u,hv,hu⟩ := MRoutine.supp_bind ha
  have ee := pre n hn l r hr
  unfold code at ee
  rw [supp_view _ (CBCR.cf_prepP ..) hv,ee] at hu
  obtain ⟨w,_,rfl⟩ := supp_map hu
  rw [eQ_out,update_G]
  exact ⟨q,l,r,_,hl,hr,List.length_take_le ..,rfl⟩

noncomputable def oracle (f : Fin 3 → W → W) (q : Fin 3 × W) (u : Unit) := PMF.pure (f q.1 q.2,u)
private theorem view_law (f : Fin 3 → W → W) (P : Prog 42) (hp : P.CoinFree) (q : W) (v : Store 42) :
    ProbOracleComp.runWith (oracle f) (view P (G Mc0 q v)) ()=PMF.pure (G Mc0 q (P.run v),()) := by
  rw [view,ProbOracleComp.runWith_sample,eval_viewCF _ hp,PMF.pure_map]

theorem law (j : Fin 3) (n : ℕ) (hn : 0<n) (f : Fin 3 → W → W) (q l r : W)
    (hr : r.length=n) (hf : (f j r).length=n) :
    ProbOracleComp.runWith (oracle f) (program j n (G Mc0 q (state l r))) () =
      PMF.pure (G Mc0 q (state r (OTP.xorWord l (f j r))),()) := by
  rw [program,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_bind,view_law f (code n) (CBCR.cf_prepP ..),PMF.pure_bind]
  dsimp only
  rw [pre n hn l r hr,query,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query]
  simp only [G_eW,CBCR.VP,Function.update_of_ne (by decide : (31:Fin 42)≠28),Function.update_of_ne (by decide : (31:Fin 42)≠36),
    CBCR.VR_apply,oracle,PMF.pure_map,PMF.pure_bind]
  change ProbOracleComp.runWith _ (view post (Function.update _ (eQ Mc0 tOut) ((f j r).take n))) ()=_
  rw [List.take_of_length_le hf.le,eQ_out,update_G,view_law _ _ flags.2]
  exact congrArg (fun v => PMF.pure (G Mc0 q v,())) (post_run n l r (f j r))

theorem preserves (j : Fin 3) (n : ℕ) (hn : 0<n) {s a : S} (hs : ready n s)
    (ha : Supp (program j n s) a) : ready n a := by
  obtain ⟨q,l,r,hl,hr,rfl⟩ := hs
  obtain ⟨t,h₁,h₂⟩ := MRoutine.supp_bind ha
  obtain ⟨u,h₃,h₄⟩ := MRoutine.supp_bind h₁
  have e : u=G Mc0 q (CBCR.VP n l r [] []) :=
    (supp_view _ (show (code n).CoinFree from CBCR.cf_prepP ..) h₃).trans (congrArg (G Mc0 q) (pre n hn l r hr))
  subst u
  obtain ⟨w,_,rfl⟩ := supp_map h₄
  rw [eQ_out,update_G] at h₂
  exact ⟨q,r,_,hr,(OTP.length_xorWord ..).trans hl,
    (supp_view _ flags.2 h₂).trans (congrArg (G Mc0 q) (post_run ..))⟩

noncomputable def triple (n : ℕ) := (phase 0 n).seq ((phase 1 n).seq (phase 2 n))
noncomputable def runThree (n : ℕ) (s : S) := program 0 n s >>= fun t => program 1 n t >>= program 2 n

theorem native (n : ℕ) (hn : 0<n) :
    SRuns (triple n) (3*clock n) (ready n) (runThree n) := by
  rw [show 3*clock n=clock n+(clock n+clock n) by omega]
  exact (sr 0 n hn).seq ((sr 1 n hn).seq (sr 2 n hn) (fun _ hs _ ha => preserves 1 n hn hs ha))
    (fun _ hs _ ha => preserves 0 n hn hs ha)

def next (f : W → W) (x : W × W) : W × W := (x.2,OTP.xorWord x.1 (f x.2))

theorem triple_law (n : ℕ) (hn : 0<n) (f : Fin 3 → W → W)
    (hf : ∀ (j : Fin 3) (x : W),x.length=n → (f j x).length=n) (q l r : W) (hl : l.length=n) (hr : r.length=n) :
    let z := next (f 2) (next (f 1) (next (f 0) (l,r)))
    ProbOracleComp.runWith (oracle f) (runThree n (G Mc0 q (state l r))) () =
      PMF.pure (G Mc0 q (state z.1 z.2),()) := by
  have h₁ : (OTP.xorWord l (f 0 r)).length=n := (OTP.length_xorWord ..).trans hl
  have h₂ : (OTP.xorWord r (f 1 (OTP.xorWord l (f 0 r)))).length=n := (OTP.length_xorWord ..).trans hr
  rw [runThree,ProbOracleComp.runWith_bind,law 0 n hn f q l r hr (hf _ _ hr),PMF.pure_bind]
  dsimp only
  rw [ProbOracleComp.runWith_bind,law 1 n hn f q _ _ h₁ (hf _ _ h₁),PMF.pure_bind]
  exact law 2 n hn f q _ _ h₂ (hf _ _ h₂)

end Foundations.FeistelHybridRounds
