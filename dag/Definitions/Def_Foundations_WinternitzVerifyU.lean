import Definitions.Def_Foundations_WinternitzHonest
import Definitions.Def_Foundations_WinternitzComplement
import Definitions.Def_Foundations_LamportVerU

/-! # Uniform Winternitz verification, including malformed signatures -/
namespace Foundations.WinternitzVerifyU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM
open Foundations.WinternitzHonest

def lp (p : Params) : Lamport.Params := ⟨p.secBits,p.len,p.chains⟩
def args (b : Bool) (m : List Bool) (ss ys : List (List Bool)) :=
  encodeTuple [m,encodeTuple ss,LamportVerU.flag b ys]
def fallback (p : Params) := args false (unary p.msgLen) (dummy p) (dummy p)
def good (B : ℕ) : Prog 42 := .prim (.cons 1 true) ⨾ .prim (.clear 41) ⨾ frmL 41 B [2,3,1]
def beginP (p : Params) : Prog 42 :=
  let B := prepVBound p+2
  .prim (.copy 30 3) ⨾ LamportCanonU.test (LamportVerU.schema (lp p)) ⨾
    .ifBlank 41 (putW 41 (fallback p)) (good B)
abbrev ins : List (Fin 42) := [9,1,2,3]
def startP (p : Params) : Prog 42 :=
  .ifBlank 0 (putW 41 (fallback p)) (parseP ins (beginP p) (prepVBound p+1))

theorem lf (p : Params) : (startP p).LoopFree :=
  ⟨loopFree_putW ..,lf_parseP ins (show (beginP p).LoopFree from ⟨trivial,LamportCanonU.lf_test _,loopFree_putW ..,trivial,trivial,lf_frmL ..⟩) _⟩
theorem cf (p : Params) : (startP p).CoinFree := by
  have a := coinFree_putW (41 : Fin 42) (fallback p)
  have b := LamportCanonU.cf_test (LamportVerU.schema (lp p))
  have c := cf_rdL (0 : Fin 42) 39 (prepVBound p+1) ins
  have d := cf_frmL 41 (prepVBound p+2) [2,3,1]
  simp only [CoinFree] at *
  simp [startP,beginP,parseP,good,coinFreeB,a,b,c,d]

noncomputable def startM (p : Params) := pM (startP p) (prepVBound p)

theorem start_nil (p : Params) : (startM p).run []=PMF.pure (fallback p) := by
  rw [startM,run_pM _ (lf p) (cf p) _ _ (by simp)]
  simp [startP,inputStore,run_ifBlank,run_putW]

open Classical in
theorem raw (p : Params) (ys : List (List Bool)) (m σ : List Bool)
    (hL : (encodeTuple [sigPw p,encodeTuple ys,m,σ]).length≤prepVBound p) :
    (startM p).run (encodeTuple [sigPw p,encodeTuple ys,m,σ]) =
      PMF.pure (if ValidSig p σ then encodeTuple [m,σ,LamportVerU.flag true ys] else fallback p) := by
  classical
  let ws := [sigPw p,encodeTuple ys,m,σ]
  let s := ld ins ws
  let sc := Function.update s 30 σ
  let st := run (LamportCanonU.test (LamportVerU.schema (lp p))) sc
  have hr := run_rdL (by decide : (0 : Fin 42) ≠ 39) (prepVBound p+1) ins ws [] (inputStore 0 (encodeTuple ws))
    (by rfl) (by decide) (by decide)
    (fun z hz => Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ hz).trans hL))
    (by simp [inputStore]) (by rfl)
  have hrd : run (rdL 0 39 (prepVBound p+1) ins) (inputStore 0 (encodeTuple ws))=s := by
    rw [hr];funext i
    simp [s,ld,ins,ws,updApp,inputStore,Function.update_apply];split_ifs <;> simp_all
  change (startM p).run (encodeTuple ws)=_
  rw [startM,run_pM _ (lf _) (cf _) _ _ hL,startP,run_ifBlank,if_neg (by simp [inputStore,ws,encodeTuple_cons]),
    parseP,run_seq,hrd,beginP,run_seq,run_prim,run_seq]
  change PMF.pure (run (.ifBlank 41 _ _) st 41)=_
  have ht := LamportCanonU.test_correct (LamportVerU.schema (lp p)) sc
  have other : ∀ i : Fin 42,i≠30 → i≠41 → st i=s i := by
    intro i hi hi';simpa [st,sc,hi] using LamportPostU.other (LamportVerU.schema (lp p)) sc i hi hi'
  have he : LamportCanonU.FitsWord (LamportVerU.schema (lp p)) σ ↔ ValidSig p σ :=
    LamportVerU.fits_iff (lp p) σ
  by_cases h : ValidSig p σ
  · have hb : st 41=[true] := ht.1.mpr (he.mpr h)
    have hlen := hL
    rw [PRFMAC.length_four] at hlen
    rw [run_ifBlank,if_neg (by simp [hb]),if_pos h,good,run_seq,run_prim,run_seq,run_prim,
      run_frmL _ _ _ _ (by decide) (by decide) (by
        intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl <;> simp (disch := decide) [Prim.apply,other,s,ws,ld,updApp] <;> omega)]
    simp (disch := decide) [Prim.apply,other,s,ws,ld,updApp,LamportVerU.flag]
  · have hb : st 41=[] := ht.2.mpr (fun e => h (he.mp e))
    simp [run_ifBlank,hb,h,run_putW]

def L₁ (p : Params) := 2*p.msgLen+4*wordsLen p+5
def L₂ (p : Params) := 2*(p.chains*(2*p.iters+1))+4*wordsLen p+5
noncomputable def tailM (p : Params) (k : ℕ) (E G : Machine) :=
  (Carry.onFirst E (L₁ p)).andThenLin
    ((Carry.onFirst (WinternitzComplement.machine p.iters p.chains) (L₂ p)).andThenLin
      ((WinternitzJobs.evaluate p k (wordsLen p+1) p.chains G).andThenLin (LamportVerU.endM (lp p))))

theorem tail_run (p : Params) (k : ℕ) (P : List Bool → List ℕ) (E : Machine)
    (hE : EncoderLaw p P E) (hr : IntoRange p.msgLen p.iters p.chains P)
    (g : Impl IterOneWay.sig) (f : List Bool → List Bool) (hf : Lamport.Computes (owParams k p) g f)
    (hfl : LenPres p.len f) (hn : 0<p.len) (b : Bool) (ys ss : List (List Bool)) (m : List Bool)
    (hy : (encodeTuple ys).length=wordsLen p) (hs : ss.length=p.chains)
    (hw : ∀ s∈ss,s.length=p.len) (hm : m.length=p.msgLen) :
    (tailM p k E (g.machine IterOneWay.Alg.eval)).run (args b m ss ys) =
      PMF.pure (encodeTuple [[b && decide (sigVals f ss (vCounts p P m)=ys)]]) := by
  obtain ⟨hc,hd⟩ := hr m hm
  have hs' : (encodeTuple ss).length=wordsLen p := by rw [Glue.length_encodeTuple_eq _ _ hw,hs,wordsLen]
  let flag := LamportVerU.flag b ys
  let rest := encodeTuple [encodeTuple ss,flag]
  have hflag : flag.length=wordsLen p+1 := by simp [flag,LamportVerU.flag,hy]
  have hrest : rest.length=4*wordsLen p+4 := by simp [rest,PRFMAC.length_two,hs',hflag];omega
  let vc := vCounts p P m
  have hl : vc.length=p.chains := by simp [vc,vCounts,hc]
  have he : (encodeTuple (sigVals f ss vc)).length=wordsLen p := by
    rw [Glue.length_encodeTuple_eq _ p.len (words_sigVals p f hfl ss hs hw vc hl),length_sigVals,hl,wordsLen]
  rw [tailM,Machine.run_andThenLin]
  change ((Carry.onFirst E _).run (MultiTapeTM.frame m++rest)).bind _=_
  rw [run_encoder_with_state hE m rest hm _ (by simp [hm,hrest,L₁];omega),PMF.pure_bind,Machine.run_andThenLin,
    Carry.run_onFirst _ _ (countsWord (P m)) rest (by
      have h := countsWord_le_range hr m hm
      simp [hrest,L₂];omega),
    WinternitzComplement.machine_run _ _ _ hc (fun c hu => le_of_mem_P p P hr hm hu),PMF.pure_map,PMF.pure_bind,
    Machine.run_andThenLin]
  change ((WinternitzJobs.evaluate p k _ p.chains _).run (encodeTuple [countsWord vc,encodeTuple ss,flag])).bind _=_
  rw [WinternitzJobs.evaluate_lists p k _ _ g f hf hfl hn flag vc ss hflag.le hl hs (by
    intro c hc;obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc;omega) hw,PMF.pure_bind]
  exact LamportVerU.end_run (lp p) b ys _ hy he

noncomputable def machine (p : Params) (k : ℕ) (E G : Machine) :=
  (truncMP (prepVBound p)).andThenLin ((startM p).andThenLin (tailM p k E G))


theorem machine_run (p : Params) (k : ℕ) (P : List Bool → List ℕ) (E : Machine)
    (hE : EncoderLaw p P E) (hr : IntoRange p.msgLen p.iters p.chains P)
    (g : Impl IterOneWay.sig) (f : List Bool → List Bool) (hf : Lamport.Computes (owParams k p) g f)
    (hfl : LenPres p.len f) (hn : 0<p.len) (ys : List (List Bool)) (hy : ys.length=p.chains)
    (hw : ∀ y∈ys,y.length=p.len) (m σ : List Bool) (hm : m.length=p.msgLen) :
    (machine p k E (g.machine IterOneWay.Alg.eval)).run (encodeTuple [sigPw p,encodeTuple ys,m,σ]) =
      PMF.pure (encodeTuple [verifyOut p f P ys m σ]) := by
  classical
  have hys : (encodeTuple ys).length=wordsLen p := by rw [Glue.length_encodeTuple_eq _ _ hw,hy,wordsLen]
  let T := tailM p k E (g.machine IterOneWay.Alg.eval)
  have reject : T.run (fallback p)=PMF.pure (encodeTuple [[false]]) := by
    have h₁ : (dummy p).length=p.chains := by simp [dummy]
    have h₂ : ∀ x∈dummy p,x.length=p.len := by
      intro x hx;rw [(List.mem_replicate.mp hx).2];simp
    have h₃ : (encodeTuple (dummy p)).length=wordsLen p := by rw [Glue.length_encodeTuple_eq _ _ h₂,h₁,wordsLen]
    simpa [T,fallback] using tail_run p k P E hE hr g f hf hfl hn false (dummy p) (dummy p) (unary p.msgLen)
      h₃ h₁ h₂ (by simp [unary])
  have ha := accepts_iff p P f hr ys hy m σ hm
  have bad (h : ¬ValidSig p σ) : verifyOut p f P ys m σ=[false] := by
    have h' : ¬Accepts p f P ys m σ := by
      intro hh;obtain ⟨ss,hs,hss,_⟩ := ha.mp hh;exact h ⟨ss,hs,hss⟩
    simp [verifyOut,h']
  let ws := [sigPw p,encodeTuple ys,m,σ]
  rw [machine,Machine.run_andThenLin,run_truncMP,PMF.pure_bind,Machine.run_andThenLin]
  change ((startM p).run (Glue.cut _ id [] (encodeTuple ws))).bind T.run=_
  by_cases hl : (encodeTuple ws).length≤prepVBound p
  · simp only [Glue.cut,hl,ite_true,id_eq]
    rw [raw p ys m σ hl,PMF.pure_bind]
    by_cases h : ValidSig p σ
    · obtain ⟨ss,hs,hss⟩ := h
      rw [if_pos (show ValidSig p σ from ⟨ss,hs,hss⟩)]
      have he : Accepts p f P ys m σ ↔ sigVals f ss (vCounts p P m)=ys := by
        constructor
        · intro a;obtain ⟨z,hz,_,h⟩ := ha.mp a;rw [hs] at hz;cases hz;exact h
        · intro h;exact ha.mpr ⟨ss,hs,hss,h⟩
      have hout := tail_run p k P E hE hr g f hf hfl hn true ys ss m hys (Lamport.decodeArgs_length hs) hss hm
      rw [← Lamport.decodeArgs_spec hs]
      change T.run (args true m ss ys)=_
      rw [hout,Lamport.decodeArgs_spec hs]
      by_cases he' : sigVals f ss (vCounts p P m)=ys <;> simp [verifyOut,he,he']
    · rw [if_neg h,reject,bad h]
  · have h : ¬ValidSig p σ := by
      rintro ⟨ss,hs,hss⟩
      apply hl
      simp only [ws,PRFMAC.length_four,hys,hm,← Lamport.decodeArgs_spec hs,Glue.length_encodeTuple_eq _ _ hss,
        Lamport.decodeArgs_length hs,prepVBound,wordsLen]
      omega
    rw [Glue.cut,if_neg hl,start_nil,PMF.pure_bind,reject,bad h]

theorem deterministic (p : Params) (k : ℕ) (E G : Machine) (he : E.Deterministic) (hg : G.Deterministic) :
    (machine p k E G).Deterministic := by
  apply Carry.deterministic_andThenLin
  · exact deterministic_boundedM _ (cf_truncP _) _
  apply Carry.deterministic_andThenLin
  · exact Kit.deterministic_machineC (.prog (startP p)) (cf p) _ _ _
  apply Carry.deterministic_andThenLin
  · exact Carry.deterministic_onFirst E he _
  apply Carry.deterministic_andThenLin
  · exact Carry.deterministic_onFirst _ (WinternitzComplement.det p.iters p.chains) _
  apply Carry.deterministic_andThenLin
  · exact WinternitzJobs.evaluate_det p k _ _ G hg
  · exact LamportEntryU.det_parse _ _ _ _ LamportVerU.cf_decide

def startCount (p : Params) :=
  let fb := 2*p.msgLen+4*wordsLen p+5
  1+(fb+1)+(4*(8*(prepVBound p+1)+2)+1)+(1+(5*wordsLen p+4)+1+(fb+1)+
    (2+(3*(5*(prepVBound p+2)+2)+1)))

theorem start_count (p : Params) : pcount (startP p) ≤ startCount p := by
  have hw : ∀ x∈dummy p,x.length=p.len := by simp [dummy]
  have hd : (encodeTuple (dummy p)).length=wordsLen p := by
    rw [Glue.length_encodeTuple_eq _ _ hw];simp [dummy,wordsLen]
  have fb : (fallback p).length=2*p.msgLen+4*wordsLen p+5 := by
    simp [fallback,args,PRFMAC.length_three,LamportVerU.flag,hd,unary];omega
  have h := LamportCanonU.count_test (LamportVerU.schema (lp p))
  have hs : (LamportVerU.schema (lp p)).length=wordsLen p := by
    simp [LamportVerU.schema,lp,wordsLen,LamportCanonU.fields_length]
  rw [hs] at h
  simp only [startCount,startP,beginP,good,parseP,pcount,pcount_rdL,pcount_frmL,pcount_putW,
    ins,fb,List.length_nil,List.length_cons]
  omega

def startCost (p : Params) := KM*(prepVBound p+startCount p+1)^2
theorem start_cost (p : Params) : (startM p).cost ≤ startCost p := by
  apply (cost_pM_le _ (lf p) _).trans
  unfold startCost;gcongr;exact start_count p

def factor (p : Params) (k : ℕ) :=
  500000*((KM+6*3^42*65*241)*(3*prepVBound p+6)^2)*
    (500000*startCost p*(500000*(4*L₁ p+15921400)*
      (500000*((4*L₂ p+15921400)*WinternitzComplement.factor p.iters p.chains)*
        (500000*WinternitzJobs.factor (owPw p k) p.len p.iters (wordsLen p+1) p.chains*LamportVerU.endCost (lp p)))))

theorem cost (p : Params) (k : ℕ) (E G : Machine) :
    (machine p k E G).cost ≤ factor p k *E.cost*G.cost^36 := by
  have h₁ := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 500000 (WinternitzJobs.evaluate_cost p k (wordsLen p+1) p.chains G))
    (LamportVerU.end_cost (lp p)))
  have hc := (Carry.cost_onFirst_le (WinternitzComplement.machine p.iters p.chains) (L₂ p)).trans
    (Nat.mul_le_mul_left _ (WinternitzComplement.cost ..))
  have h₂ := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 hc) h₁)
  have h₃ := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 500000 (cost_encoder_with_state E (L₁ p))) h₂)
  have h₄ := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (start_cost p)) h₃)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (cost_truncMP _)) h₄).trans (le_of_eq ?_)
  unfold factor Carry.onFirstFactor;ring

end Foundations.WinternitzVerifyU
