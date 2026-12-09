import Definitions.Def_Foundations_ThresholdSignatureFinish

/-! # Reject malformed final submissions before extracting the signature component -/
namespace Foundations.ThresholdSignatureGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM Cslib MRoutine ElGamalM GlueP EtMR GGMHM
open GenericThresholdSig (Word)
open ThresholdSetupPacket (table)

def parsed (q : Word) := [unframe q,unframe (dropFrame q)]
def valid (q : Word) := decide (encodeTuple (parsed q)=q)

theorem decode (q : Word) : decodeArgs 2 q=if valid q then some (parsed q) else none := by
  classical
  have recon (xs : List Word) (hl : xs.length=2) (he : encodeTuple xs=q) : parsed q=xs := by
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
    simp [←he,parsed,encodeTuple_cons,encodeTuple_nil]
  by_cases h : encodeTuple (parsed q)=q
  · have e := CPACipher.decodeArgs_encodeTuple (parsed q)
    rw [h] at e
    rw [if_pos (show valid q=true from decide_eq_true h)]
    exact e
  · have hn : ¬∃ xs : List Word,xs.length=2 ∧ encodeTuple xs=q := by
      rintro ⟨xs,hl,he⟩
      exact h ((recon xs hl he) ▸ he)
    simp [valid,h,decodeArgs,hn]

def test (N : ℕ) : Prog 42 :=
  .prim (.copy 17 0) ⨾ rdN 18 17 39 (N+1) ⨾ rdN 19 17 39 (N+1) ⨾
    frmL 20 N [18,19] ⨾ .prim (.eq 20 0 21) ⨾ clrs [17,20]

private theorem wordLen : ∀ w : Word,(unframe w).length≤w.length
  | true :: _ :: xs => by simp only [unframe,List.length_cons];have := wordLen xs;omega
  | [] | [true] | false :: _ => by simp [unframe]

theorem test_run (N : ℕ) (q st : Word) (hq : q.length≤N) :
    run (test N) (table q [] st)=Function.update (table q [] st) 21 [valid q] := by
  have a := (wordLen q).trans hq
  have b := (HashSignS.length_dropFrame_le q).trans hq
  have c := (wordLen (dropFrame q)).trans b
  simp only [test,run_seq,run_prim,Prim.apply]
  rw [HashSignS.run_rdN_gen (o:=18) (x:=17) (d:=39) (by decide) (by decide) (by decide) _ _
    (by simp [table,Inline.layout]) (by simp [table,Inline.layout];omega),
    HashSignS.run_rdN_gen (o:=19) (x:=17) (d:=39) (by decide) (by decide) (by decide) _ _
      (by simp [table,Inline.layout]) (by simp [table,Inline.layout];omega),
    run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [table,Inline.layout] <;> omega)]
  funext i
  rw [run_clrs]
  fin_cases i <;> simp [table,Inline.layout,clrL,valid,parsed]
  congr 1

def program (N n t B j : ℕ) :=
  test N ⨾ .ifBit 21 (.prim (.clear 21) ⨾ ThresholdSignatureFinish.program N n t B j) (.prim (.clear 21))

theorem program_run (p : ThresholdSig.Params) (N B j : ℕ) (q st : Word) (hq : q.length≤N) :
    run (program N p.n p.t B j) (table q [] st)=
      table q (GenericThresholdSig.Adaptive.submission p B j q) st := by
  have clearFlag : (prim (.clear 21)).run (Function.update (table q [] st) 21 [valid q])=table q [] st := by
    funext i;by_cases i=21 <;> simp_all [run_prim,Prim.apply,Function.update_apply,table,Inline.layout]
  rw [program,run_seq,test_run _ _ _ hq,run_ifBit]
  by_cases hv : valid q=true
  · rw [if_pos (by simp [hd,hv]),run_seq,clearFlag]
    let m := unframe q
    let w := unframe (dropFrame q)
    have eqn : encodeTuple [m,w]=q := of_decide_eq_true hv
    rw [←eqn,ThresholdSignatureFinish.forgery _ _ _ _ _ _ _ _ (eqn ▸ hq)]
    simp only [GenericThresholdSig.Adaptive.submission,GenericThresholdSig.Adaptive.candidate,
      show decodeArgs 2 (encodeTuple [m,w]) = some [m,w] from CPACipher.decodeArgs_encodeTuple [m,w]]
    simp only [bind,Option.bind] <;> cases GenericThresholdSig.SecurityTrace.extract p.n p.t B j w <;> rfl
  · rw [if_neg (by simp [hd,hv]),clearFlag]
    simp [GenericThresholdSig.Adaptive.submission,GenericThresholdSig.Adaptive.candidate,decode,hv]

def count (N n t B j : ℕ) := ThresholdSignatureFinish.count N n t B j+100*(N+1)

theorem bounds (N n t B j : ℕ) : (program N n t B j).LoopFree ∧
    (program N n t B j).CoinFree ∧ (program N n t B j).pcount≤count N n t B j := by
  obtain ⟨lf,cf,cnt⟩ := ThresholdSignatureFinish.resources N n t B j
  have a := cf_rdN (18:Fin 42) 17 39 (N+1)
  have b := cf_rdN (19:Fin 42) 17 39 (N+1)
  have c := cf_frmL (20:Fin 42) N [18,19]
  have d := cf_clrs [17,20]
  refine ⟨?_,?_,?_⟩
  · simp [program,test,LoopFree,lf_rdN,lf_frmL,lf_clrs,lf]
  · simp only [CoinFree] at *
    simp [program,test,coinFreeB, *]
  · simp [program,test,count,pcount,pcount_rdN,pcount_frmL,pcount_clrs];omega

noncomputable def routine (ops N n t B j V : ℕ) :=
  fwdF (liftOps (ops':=ops) (XProg.prog (program N n t B j)).compile)
    (RejectionForward.work (count N n t B j) V)

theorem resources (ops N n t B j V : ℕ) : (routine ops N n t B j V).time=RejectionForward.work (count N n t B j) V ∧
    Fintype.card (routine ops N n t B j V).State≤60*count N n t B j := by
  refine ⟨rfl,?_⟩
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree (bounds ..).1).trans (Nat.mul_le_mul_left _ (bounds ..).2.2)

theorem forwards {ops : ℕ} {τ : Type} (O : Fin ops × Word → StateT τ PMF Word)
    (p : ThresholdSig.Params) (N B j V : ℕ) (q st : Word) (hq : q.length≤N)
    (fitN : N≤V) (fitS : st.length≤V) :
    Relay.FwdRuns O (routine ops N p.n p.t B j V) (table q [] st)
      (fun u => PMF.pure (table q (GenericThresholdSig.Adaptive.submission p B j q) st,u)) := by
  let P := program N p.n p.t B j
  let s := table q [] st
  have fit : Fits s (fun _ => V) := by intro i;simp only [s,table,Inline.layout];split_ifs <;> simp_all <;> omega
  obtain ⟨lf,cf,cnt⟩ := bounds N p.n p.t B j
  have ht := timeBoundT_le_pcount P lf (fun _ => V) (fun _ => le_refl V)
  have clock : P.timeBoundT (fun _ => V) ≤ RejectionForward.work (count N p.n p.t B j) V := by
    change P.pcount≤_ at cnt
    apply ht.trans (Nat.mul_le_mul cnt _);omega
  have localRun := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf _ lf) (fun _ => V))
  have cert := localRun.mono (show (XProg.prog P).timeBoundT (fun _ => V) ≤ _ from clock)
    (P':=fun v => v=s) (fun _ e => e ▸ fit)
  have den : P.denote s = pure (table q (GenericThresholdSig.Adaptive.submission p B j q) st) := by
    rw [denote_eq_run_of_coinFree P cf]
    exact congrArg pure (program_run p N B j q st hq)
  simpa only [routine,ProbOracleComp.runWith_sample,XProg.denote,den,ProbComp.eval_pure,PMF.pure_map]
    using fwdRuns_of_sruns O _ _ cert s rfl

end Foundations.ThresholdSignatureGate
