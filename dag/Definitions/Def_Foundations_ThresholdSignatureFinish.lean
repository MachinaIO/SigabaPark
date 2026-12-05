import Definitions.Def_Foundations_ThresholdSignatureRows

/-! # Physical extraction and framing of the ordinary forgery -/
namespace Foundations.ThresholdSignatureFinish
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM Cslib MRoutine ElGamalM GlueP EtMR GGMHM
open GenericThresholdSig (Word)
open ThresholdSetupPacket (table)
open ThresholdSignatureRows (env pick pairs)

def readP (N j : ℕ) : Prog 42 :=
  .prim (.copy 14 0) ⨾ rdN 15 14 39 (N+1) ⨾ rdN 16 14 39 (N+1) ⨾
    rdN 4 16 39 (N+1) ⨾ rdN 5 16 39 (N+1) ⨾ putW 12 (List.replicate j false)

def base (q st m w : Word) (j : ℕ) : Store 42 :=
  Function.update (Function.update (Function.update (table q [] st) 15 m) 16 (dropFrame (dropFrame w))) 12 (List.replicate j false)

theorem read_run (N j : ℕ) (m w st : Word) (h : (encodeTuple [m,w]).length≤N) :
    let q := encodeTuple [m,w]
    run (readP N j) (table q [] st) = env (base q st m w j) (unframe w) (unframe (dropFrame w)) none := by
  intro q
  have hw : w.length≤N := by simp [GGM.length_encodeTuple'] at h; omega
  have hm : m.length≤N := by simp [GGM.length_encodeTuple'] at h; omega
  have hr := (HashSignS.length_dropFrame_le w).trans hw
  have eqn : q=frame m++frame w := by simp [q,encodeTuple_cons,encodeTuple_nil]
  simp only [readP,run_seq,run_prim,Prim.apply,run_putW]
  rw [run_rdN (o:=15) (x:=14) (d:=39) (by decide) (by decide) (by decide) m (frame w) _ _
    (by simpa [table,Inline.layout] using eqn) (by simp [table,Inline.layout]) (by omega),
    run_rdN (o:=16) (x:=14) (d:=39) (by decide) (by decide) (by decide) w [] _ _
    (by simp [table,Inline.layout]) (by simp [table,Inline.layout]) (by omega),
    HashSignS.run_rdN_gen (o:=4) (x:=16) (d:=39) (by decide) (by decide) (by decide) _ _
      (by simp [table,Inline.layout]) (by simp [table,Inline.layout];omega),
    HashSignS.run_rdN_gen (o:=5) (x:=16) (d:=39) (by decide) (by decide) (by decide) _ _
      (by simp [table,Inline.layout]) (by simp [table,Inline.layout];omega)]
  funext i
  simp only [env,base]
  by_cases i=4 <;> by_cases i=5 <;> by_cases i=12 <;> by_cases i=14 <;> by_cases i=15 <;> by_cases i=16 <;>
    simp_all [Function.update_apply,table,Inline.layout]
  by_cases i=8 <;> by_cases i=9 <;> simp_all

def flush (N B : ℕ) : Prog 42 :=
  .ifBlank 8 (Prog.nop 1) (frmN 1 15 N ⨾ frmN 1 9 B) ⨾ clrs [4,5,8,9,12,14,15,16]

def output (m : Word) (o : Option Word) : Word := o.elim [] (fun v => encodeTuple [m,v])

theorem flush_run (N B j : ℕ) (q st m w is vs : Word) (f : Option Word) (hm : m.length≤N)
    (hb : ∀ v ∈ f,v.length≤B) :
    run (flush N B) (env (base q st m w j) is vs f)=table q (output m f) st := by
  cases f with
  | none =>
    simp only [flush,run_seq,run_ifBlank]
    rw [if_pos (by simp [env]),run_nop]
    funext i
    rw [run_clrs]
    fin_cases i <;> simp [env,base,table,Inline.layout,output]
  | some v =>
    have hv := hb v rfl
    simp only [flush,run_seq,run_ifBlank]
    rw [if_neg (by simp [env]),
      run_frmN (by decide : (1:Fin 42)≠15) _ _ (by simpa [env,base] using hm),
      run_frmN (by decide : (1:Fin 42)≠9) _ _ (by simpa [env,base] using hv)]
    funext i
    rw [run_clrs]
    fin_cases i <;> simp [env,base,table,Inline.layout,output,encodeTuple_cons,encodeTuple_nil]

def program (N n t B j : ℕ) := readP N j ⨾ ThresholdSignatureRows.code N n B t ⨾ flush N B

private theorem wordLen : ∀ w : Word,(unframe w).length≤w.length
  | true :: _ :: xs => by simp only [unframe,List.length_cons];have := wordLen xs;omega
  | [] | [true] | false :: _ => by simp [unframe]

private theorem partsLen (B t : ℕ) (w : Word) : ∀ v ∈ GenericThresholdSig.ShareTape.parts B t w,v.length≤B := by
  induction t generalizing w with
  | zero => simp [GenericThresholdSig.ShareTape.parts]
  | succ t ih =>
    intro v hv
    simp only [GenericThresholdSig.ShareTape.parts,List.mem_cons] at hv
    rcases hv with rfl|h
    · simp
    · exact ih _ _ h

theorem forgery (N n t B j : ℕ) (m w st : Word) (h : (encodeTuple [m,w]).length≤N) :
    run (program N n t B j) (table (encodeTuple [m,w]) [] st) =
      table (encodeTuple [m,w]) (output m (GenericThresholdSig.SecurityTrace.extract n t B j w)) st := by
  let q := encodeTuple [m,w]
  have hw : w.length≤N := by simp [GGM.length_encodeTuple'] at h;omega
  have hm : m.length≤N := by simp [GGM.length_encodeTuple'] at h;omega
  have hi := (wordLen w).trans hw
  have hv := (wordLen (dropFrame w)).trans ((HashSignS.length_dropFrame_le w).trans hw)
  rw [program,run_seq,read_run _ _ _ _ _ h,run_seq,ThresholdSignatureRows.code_run _ _ _ j _ _
    (by intro i e;simp only [List.mem_cons,List.not_mem_nil,or_false] at e;rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    (by simp [base]) _ _ _ hi hv]
  apply flush_run _ _ _ _ _ _ _ _ _ _ hm
  intro v h
  simp only [Option.none_or,pick,Option.mem_map] at h
  obtain ⟨x,hx,rfl⟩ := h
  have mem := List.mem_of_find?_eq_some hx
  exact partsLen B t _ _ (List.of_mem_zip mem).2

def count (N n t B j : ℕ) := t*(20*N+4*n+4*B+60)+100*(N+B+j+1)

theorem resources (N n t B j : ℕ) : (program N n t B j).LoopFree ∧
    (program N n t B j).CoinFree ∧ (program N n t B j).pcount≤count N n t B j := by
  obtain ⟨lf,cf⟩ := ThresholdSignatureRows.shape N n B t
  have a := cf_rdN (15:Fin 42) 14 39 (N+1)
  have b := cf_rdN (16:Fin 42) 14 39 (N+1)
  have c := cf_rdN (4:Fin 42) 16 39 (N+1)
  have d := cf_rdN (5:Fin 42) 16 39 (N+1)
  have e := coinFree_putW (12:Fin 42) (List.replicate j false)
  have f := cf_frmN (1:Fin 42) 15 N
  have g := cf_frmN (1:Fin 42) 9 B
  have k := cf_clrs [4,5,8,9,12,14,15,16]
  refine ⟨?_,?_,?_⟩
  · simp [program,readP,flush,Prog.nop,LoopFree,lf_rdN,lf_frmN,lf_clrs,loopFree_putW,lf]
  · simp only [CoinFree] at *
    simp [program,readP,flush,Prog.nop,coinFreeB, *]
  · have := ThresholdSignatureRows.count N n B t
    simp [count,program,readP,flush,Prog.nop,pcount,pcount_clrs,pcount_rdN,pcount_frmN,pcount_putW]
    omega

noncomputable def routine (ops N n t B j V : ℕ) :=
  fwdF (liftOps (ops':=ops) (XProg.prog (program N n t B j)).compile)
    (RejectionForward.work (count N n t B j) V)

theorem clock_states (ops N n t B j V : ℕ) :
    (routine ops N n t B j V).time=RejectionForward.work (count N n t B j) V ∧
      Fintype.card (routine ops N n t B j V).State≤60*count N n t B j := by
  refine ⟨rfl,?_⟩
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree (resources ..).1).trans (Nat.mul_le_mul_left _ (resources ..).2.2)

theorem forwards {ops : ℕ} {τ : Type} (O : Fin ops × Word → StateT τ PMF Word)
    (N n t B j V : ℕ) (m w st : Word) (h : (encodeTuple [m,w]).length≤N)
    (fitN : N≤V) (fitS : st.length≤V) :
    let q := encodeTuple [m,w]
    Relay.FwdRuns O (routine ops N n t B j V) (table q [] st)
      (fun u => PMF.pure (table q (output m (GenericThresholdSig.SecurityTrace.extract n t B j w)) st,u)) := by
  intro q
  let P := program N n t B j
  let s := table q [] st
  have fit : Fits s (fun _ => V) := by intro i;simp only [s,table,Inline.layout];split_ifs <;> simp_all [q] <;> omega
  obtain ⟨lf,cf,cnt⟩ := resources N n t B j
  have ht := timeBoundT_le_pcount P lf (fun _ => V) (fun _ => le_refl V)
  have clock : P.timeBoundT (fun _ => V) ≤ RejectionForward.work (count N n t B j) V := by
    change P.pcount ≤ count N n t B j at cnt
    apply ht.trans (Nat.mul_le_mul cnt _);omega
  have localRun := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf _ lf) (fun _ => V))
  have cert := localRun.mono (show (XProg.prog P).timeBoundT (fun _ => V) ≤ _ from clock)
    (P':=fun v => v=s) (fun _ e => e ▸ fit)
  have den : P.denote s = pure (table q (output m (GenericThresholdSig.SecurityTrace.extract n t B j w)) st) := by
    rw [denote_eq_run_of_coinFree P cf]
    exact congrArg pure (forgery N n t B j m w st h)
  simpa only [routine,ProbOracleComp.runWith_sample,XProg.denote,den,ProbComp.eval_pure,PMF.pure_map]
    using fwdRuns_of_sruns O _ _ cert s rfl

end Foundations.ThresholdSignatureFinish
