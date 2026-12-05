import Definitions.Def_Foundations_WinternitzBatch

/-! # Complementing a tuple of unary Winternitz counts before verification -/
namespace Foundations.WinternitzComplement
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def pair (s : Store 42) (c d : ℕ) := Function.update (Function.update s 1 (unary c)) 2 (unary d)
def subP : ℕ → Prog 42
  | 0 => Prog.nop 1
  | k+1 => .ifBlank 1 (Prog.nop 1) (.prim (.tail 1) ⨾ .prim (.tail 2) ⨾ subP k)

theorem sub_run (k c d : ℕ) (s : Store 42) (hc : c≤k) (hd : c≤d) :
    run (subP k) (pair s c d)=pair s 0 (d-c) := by
  induction k generalizing c d with
  | zero =>
    obtain rfl : c=0 := by omega
    simp [subP,run_nop]
  | succ k ih =>
    cases c with
    | zero => simp [subP,pair,unary,run_ifBlank,run_nop]
    | succ c =>
      cases d with
      | zero => omega
      | succ d =>
        rw [subP,run_ifBlank,if_neg (by simp [pair,unary,List.replicate_succ]),run_seq,run_prim,run_seq,run_prim]
        have h : (Prim.tail 2).apply ((Prim.tail 1).apply (pair s (c+1) (d+1)))=pair s c d := by
          funext i;by_cases h : i=1 <;> by_cases h' : i=2 <;>
            simp_all [Prim.apply,pair,unary,List.replicate_succ,Function.update_apply]
        rw [h,ih c d (by omega) (by omega),Nat.succ_sub_succ_eq_sub]

def one (d : ℕ) := rdN (1 : Fin 42) 0 39 (d+1) ⨾ putW 2 (unary d) ⨾ subP d ⨾ frmN 41 2 d
def pass (d : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 41
  | k+1 => one d ⨾ pass d k

def regs (x pre : List Bool) : Store 42 := ld [0,41] [x,pre]

theorem one_run (c d : ℕ) (rest pre : List Bool) (hd : c≤d) :
    run (one d) (regs (MultiTapeTM.frame (unary c) ++ rest) pre) =
      regs rest (pre ++ MultiTapeTM.frame (unary (d-c))) := by
  let s := regs rest pre
  have h : run (rdN 1 0 39 (d+1)) (regs (MultiTapeTM.frame (unary c)++rest) pre)=
      Function.update s 1 (unary c) := by
    rw [run_rdN (by decide) (by decide) (by decide) (unary c) rest _ _ (by rfl) (by rfl) (by simp [unary];omega)]
    funext i
    by_cases h : i=0 <;> by_cases h' : i=1 <;> simp_all [s,regs,ld,updApp,Function.update_apply]
  rw [one,run_seq,h,run_seq,run_putW]
  change run (subP d ⨾ _) (pair s c d)=_
  rw [run_seq,sub_run _ _ _ _ hd hd,run_frmN (by decide) _ _ (by simp [pair,unary])]
  funext i
  by_cases h : i=0 <;> by_cases h' : i=1 <;> by_cases ht : i=2 <;> by_cases ho : i=41 <;>
    simp_all [s,regs,pair,ld,updApp,unary,Function.update_apply]

theorem pass_run (d : ℕ) (cs : List ℕ) (pre : List Bool) (hd : ∀ c∈cs,c≤d) :
    run (pass d cs.length) (regs (countsWord cs) pre)=
      regs [] (pre++countsWord (cs.map (d-·))) := by
  induction cs generalizing pre with
  | nil => simp [countsWord,encodeTuple_nil,pass,run_nop]
  | cons c cs ih =>
    change run (one d ⨾ pass d cs.length) (regs (MultiTapeTM.frame (unary c)++countsWord cs) pre)=_
    rw [run_seq,one_run _ _ _ _ (hd _ (by simp)),ih _ (fun z hz => hd z (by simp [hz]))]
    simp [countsWord,encodeTuple_cons,List.append_assoc]

theorem sub_lf : ∀ k,(subP k).LoopFree
  | 0 => trivial
  | k+1 => ⟨trivial,trivial,trivial,sub_lf k⟩
theorem sub_cf : ∀ k,(subP k).CoinFree
  | 0 => by rfl
  | k+1 => by simpa [subP,CoinFree,coinFreeB,Prog.nop] using sub_cf k
theorem one_lf (d : ℕ) : (one d).LoopFree := ⟨lf_rdN ..,loopFree_putW ..,sub_lf _,lf_frmN ..⟩
theorem one_cf (d : ℕ) : (one d).CoinFree := by
  have a := cf_rdN (1 : Fin 42) 0 39 (d+1)
  have b := coinFree_putW (2 : Fin 42) (unary d)
  have c := sub_cf d
  have e := cf_frmN (41 : Fin 42) 2 d
  simp only [CoinFree] at *
  simp [one,coinFreeB,a,b,c,e]
theorem lf (d : ℕ) : ∀ k,(pass d k).LoopFree
  | 0 => trivial
  | k+1 => ⟨one_lf d,lf d k⟩
theorem cf (d : ℕ) : ∀ k,(pass d k).CoinFree
  | 0 => by rfl
  | k+1 => by simpa [pass,CoinFree,coinFreeB] using And.intro (one_cf d) (cf d k)

noncomputable def machine (d K : ℕ) := pM (pass d K) (K*(2*d+1))

theorem machine_run (d K : ℕ) (cs : List ℕ) (hk : cs.length=K) (hd : ∀ c∈cs,c≤d) :
    (machine d K).run (countsWord cs)=PMF.pure (countsWord (cs.map (d-·))) := by
  have h : (countsWord cs).length≤K*(2*d+1) := by
    apply (Glue.length_encodeTuple_le _ d ?_).trans (by simp [hk])
    intro z hz;obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz;simpa [unary] using hd c hc
  rw [machine,run_pM _ (lf ..) (cf ..) _ _ h]
  have he : inputStore (0 : Fin 42) (countsWord cs)=regs (countsWord cs) [] := by
    funext i;by_cases h : i=0 <;> by_cases h' : i=41 <;> simp_all [inputStore,regs,ld,updApp,Function.update_apply]
  rw [he,← hk,pass_run d cs [] hd,List.nil_append]
  rfl

theorem det (d K : ℕ) : (machine d K).Deterministic :=
  Kit.deterministic_machineC (.prog (pass d K)) (cf ..) _ _ _

theorem count_sub : ∀ k,pcount (subP k)=4*k+1
  | 0 => by rfl
  | k+1 => by simp [subP,Prog.nop,pcount,count_sub k];omega

theorem count (d : ℕ) : ∀ k,pcount (pass d k)=k*(8*(d+1)+2+(d+1)+(4*d+1)+(5*d+2))+1
  | 0 => by simp [pass,Prog.nop,pcount]
  | k+1 => by simp only [pass,one,pcount,pcount_rdN,pcount_putW,length_unary,count_sub,pcount_frmN,count d k];ring

def factor (d K : ℕ) := KM*(K*(2*d+1)+(K*(8*(d+1)+2+(d+1)+(4*d+1)+(5*d+2))+1)+1)^2
theorem cost (d K : ℕ) : (machine d K).cost≤factor d K := by
  simpa [machine,factor,count] using cost_pM_le (pass d K) (lf ..) (K*(2*d+1))

end Foundations.WinternitzComplement
