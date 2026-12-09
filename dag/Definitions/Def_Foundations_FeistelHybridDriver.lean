import Definitions.Def_Foundations_FeistelHybridRounds

namespace Foundations.FeistelHybridDriver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine GlueP GGMHM
open ElGamalM EtMM EtMR CTRR FeistelHybridRounds

def admissible (n : ℕ) (q : W) := q.length=n+n
def initial (n : ℕ) (q : W) := Function.update (lv [] [true]) 39 (q.take (n+n+1))
def load (n : ℕ) : Prog 42 :=
  .prim (.copy 7 39) ⨾ .prim (.carry EtMR.zeroOp 7 7) ⨾ putW 8 (List.replicate (n+n) false) ⨾
  .prim (.eq 7 8 9) ⨾ .ifBit 9
    (mvL 30 39 n ⨾ .prim (.copy 31 39) ⨾ keepP [2,30,31]) (keepP [])
def finish (n : ℕ) : Prog 42 := .prim (.copy 1 30) ⨾ mvL 1 31 n ⨾ keepP [1,2]
def reject : Prog 42 := putW 2 [true]

theorem flags (n : ℕ) : (load n).LoopFree ∧ (load n).CoinFree ∧ (finish n).LoopFree ∧ (finish n).CoinFree := by
  have h := cf_mvL (30:Fin 42) 39 n
  have g := cf_mvL (1:Fin 42) 31 n
  have p := coinFree_putW (8:Fin 42) (List.replicate (n+n) false)
  have a := cf_keepP ([2,30,31] : List (Fin 42))
  have b := cf_keepP ([] : List (Fin 42))
  have c := cf_keepP ([1,2] : List (Fin 42))
  simp only [CoinFree] at *
  simp [load,finish,LoopFree,coinFreeB,lf_mvL,lf_keepP,loopFree_putW,h,g,p,a,b,c]

theorem load_run (n : ℕ) (q : W) : (load n).run (initial n q)=
    if q.length=n+n then state (q.take n) (q.drop n) else lv [] [] := by
  simp only [load,run_seq,run_putW,run_prim,Prim.apply,run_ifBit]
  by_cases h : q.length=n+n
  · have short : q.length≤n+n+1 := by omega
    simp only [Function.update_apply,initial,lv,↓reduceIte,EtMR.carryOp_zeroOp,
      List.take_of_length_le short,h,List.length_replicate,decide_true,hd,List.headD_cons,ite_true]
    funext i
    simp only [run_seq,run_mvL (by decide : (30:Fin 42)≠39),run_prim,Prim.apply,run_keepP,state,CBCR.VR_apply]
    split_ifs <;> simp_all [Function.update_apply,initial,lv,run_keepP]
  · have he : (q.take (n+n+1)).length≠n+n := by rw [List.length_take];omega
    rw [List.length_take] at he
    simp [Function.update_apply,initial,lv,EtMR.carryOp_zeroOp,List.replicate_inj,he,h,hd,run_keepP]
    funext i
    rw [run_keepP]
    simp [lv]

theorem finish_run (n : ℕ) (l r : W) (hr : r.length=n) :
    (finish n).run (state l r)=lv (l++r) [true] := by
  funext i
  simp only [finish,run_seq,run_prim,Prim.apply,run_mvL (by decide : (1:Fin 42)≠31),run_keepP,state,CBCR.VR_apply,lv]
  split_ifs <;> simp_all [Function.update_apply,CBCR.VR_apply,List.take_of_length_le hr.le]

def lengths (n : ℕ) : Fin 42 → ℕ := fun _ => n+n+2
noncomputable def readF (n : ℕ) (s : S) : Comp S := pure (Function.update s (eT Mc0 tOut) ((s (eT Mc0 tIn)).take (n+n+1)))
noncomputable def handler (n : ℕ) :=
  ((takePhase (Op := Fin 3) (n+n) (eT Mc0)).seq (liftOps (ops' := 3) (viewPhase Mc0 (load n)))).seq
    (MultiTapePTM.branch (eW Mc0 2) ((triple n).seq (liftOps (ops' := 3) (viewPhase Mc0 (finish n))))
      (liftOps (ops' := 3) (viewPhase Mc0 reject)))
noncomputable def time (n : ℕ) :=
  (takeTime (n+n)+(load n).timeBoundT (lengths n))+
    ((3*clock n+(finish n).timeBoundT (lengths n)+reject.timeBoundT (lengths n))+1)
noncomputable def program (n : ℕ) (s : S) : Comp S :=
  (readF n s >>= view (load n)) >>= fun t =>
    if t (eW Mc0 2)=[] then view reject t else runThree n t >>= view (finish n)

private theorem triple_pres (n : ℕ) (hn : 0<n) {t a : S} (hs : ready n t) (ha : Supp (runThree n t) a) : ready n a := by
  obtain ⟨u,h₁,h₂⟩ := MRoutine.supp_bind ha
  obtain ⟨v,h₃,h₄⟩ := MRoutine.supp_bind h₂
  exact preserves 2 n hn (preserves 1 n hn (preserves 0 n hn hs h₁) h₃) h₄

theorem phases (n : ℕ) (hn : 0<n) : SRuns (handler n) (time n) CTRR.P0 (program n) := by
  have t := (srunsTake (Op := Fin 3) (n+n) (eT Mc0)).mono le_rfl (P' := CTRR.P0)
    (by rintro s ⟨q,rfl⟩;rw [eT_out,eT_2];simp [lv])
  have i := ((srunsView Mc0 (load n) (wf_of_lf _ (flags n).1) (lengths n)).lift (ops' := 3)).mono le_rfl
    (P' := fun s => ∃ q,s=G Mc0 q (initial n q)) (by
      rintro s ⟨q,rfl⟩;rw [G_comp];intro x;simp [initial,lv,lengths,Function.update_apply];split_ifs <;> simp_all <;> omega)
  have front := t.seq i (fun s hs a ha => by
    obtain ⟨q,rfl⟩ := hs;rw [supp_pure ha,eT_out,eT_in,G_zero,update_G];exact ⟨q,rfl⟩)
  have f := ((srunsView Mc0 (finish n) (wf_of_lf _ (flags n).2.2.1) (lengths n)).lift (ops' := 3)).mono le_rfl
    (P' := ready n) (by
      rintro s ⟨q,l,r,hl,hr,rfl⟩;rw [G_comp];intro x;simp [state,CBCR.VR_apply,lengths];split_ifs <;> simp_all <;> omega)
  have z := ((srunsView Mc0 reject (wf_of_lf _ (loopFree_putW ..)) (lengths n)).lift (ops' := 3)).mono le_rfl
    (P' := fun s => ∃ q,s=G Mc0 q (lv [] [])) (by
      rintro s ⟨q,rfl⟩;rw [G_comp];intro x;simp [lv,lengths])
  have yes := (native n hn).seq f (fun _ hs _ ha => triple_pres n hn hs ha)
  have branch := SRuns.branch (eW Mc0 2) (yes.mono (Nat.le_add_right _ (reject.timeBoundT (lengths n))) (fun _ h => h))
    (z.mono (Nat.le_add_left _ _) (fun _ h => h))
  apply front.seq branch
  intro s hs a ha
  obtain ⟨q,rfl⟩ := hs
  obtain ⟨u,h₁,h₂⟩ := MRoutine.supp_bind ha
  rw [supp_pure h₁,eT_out,eT_in,G_zero,update_G] at h₂
  change Supp (view (load n) (G Mc0 q (initial n q))) a at h₂
  rw [supp_view _ (flags n).2.1 h₂,load_run]
  by_cases h : q.length=n+n
  · simp only [h,ite_true,G_eW,state,CBCR.VR_apply,↓reduceIte,List.cons_ne_nil,not_false_eq_true,true_implies,false_implies,and_true]
    intro _
    exact ⟨q,_,_,by simp [h],by simp [h],rfl⟩
  · simp [h,lv];exact ⟨q,rfl⟩

def output (n : ℕ) (f : Fin 3 → W → W) (q : W) :=
  if q.length=n+n then
    let z := next (f 2) (next (f 1) (next (f 0) (q.take n,q.drop n)))
    z.1++z.2
  else []

private theorem view_eq (f : Fin 3 → W → W) (P : Prog 42) (hp : P.CoinFree) (q : W) (v : Store 42) :
    ProbOracleComp.runWith (oracle f) (view P (G Mc0 q v)) ()=PMF.pure (G Mc0 q (P.run v),()) := by
  rw [view,ProbOracleComp.runWith_sample,eval_viewCF _ hp,PMF.pure_map]

theorem law (n : ℕ) (hn : 0<n) (f : Fin 3 → W → W) (hf : ∀ (j : Fin 3) (x : W),x.length=n → (f j x).length=n) (q : W) :
    ProbOracleComp.runWith (oracle f) (program n (G Mc0 q (lv [] [true]))) ()=
      PMF.pure (G Mc0 q (lv (output n f q) [true]),()) := by
  rw [program,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_bind,readF,ProbOracleComp.runWith_pure,PMF.pure_bind]
  dsimp only
  rw [eT_out,eT_in,G_zero,update_G,view_eq _ _ (flags n).2.1]
  change (PMF.pure (G Mc0 q ((load n).run (initial n q)),())).bind _=_
  rw [load_run,PMF.pure_bind];dsimp only
  by_cases h : q.length=n+n
  · simp only [h,ite_true,G_eW,state,CBCR.VR_apply,↓reduceIte]
    rw [if_neg (by decide),ProbOracleComp.runWith_bind]
    have hl : (q.take n).length=n := by simp [h]
    have hr : (q.drop n).length=n := by simp [h]
    have tripleEq := triple_law n hn f hf q _ _ hl hr
    unfold state at tripleEq
    rw [tripleEq,PMF.pure_bind]
    dsimp only
    rw [view_eq _ _ (flags n).2.2.2]
    change PMF.pure (G Mc0 q ((finish n).run (state _ _)),())=_
    rw [finish_run]
    · simp [output,h]
    · simp [next,h]
  · simp only [h,ite_false,G_eW,lv,↓reduceIte,ite_true,output]
    rw [if_pos (by decide),view_eq f reject (coinFree_putW ..)]
    have z : reject.run (lv [] [])=lv [] [true] := by
      funext i
      simp [reject,run_putW,lv,Function.update_apply]
      rintro rfl; decide
    rw [z]

end Foundations.FeistelHybridDriver
