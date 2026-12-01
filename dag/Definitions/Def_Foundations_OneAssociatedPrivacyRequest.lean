import Definitions.Def_Foundations_OneAssociatedSigningCost
import Definitions.Def_Foundations_NonceRouteHandler

/-! Encode the encryption query and its private continuation. An empty
physical query is neutral at the one-use cipher host. -/
namespace Foundations.OneAssociatedPrivacyRequest
open Cslib Turing SigabaNeo Tape Tape.Prog HashSignS EtMR GlueP ElGamalM GGMHM
open OneAssociatedGame (Params W)
def pack (N : ℕ) : Prog 42 := frmL 21 N [28,5,2] ⨾ frmL 41 (8*N+4) [6,21]
def success (N : ℕ) : Prog 42 := rdL 40 8 (N+1) [3,4,5] ⨾ frmL 6 N [3,4] ⨾ pack N
noncomputable def body (p : Params) (N : ℕ) : Prog 42 := OneAssociatedHostGate.first p ⨾
  .ifBit 28 (success N) (pack N)
def load : Prog 42 := .prim (.copy 39 35) ⨾ .prim (.clear 35)
noncomputable def machine (p : Params) (N : ℕ) := parseM [2,35] (load ⨾ body p N) (N+1) (4*N+2)
def fields (parsed : Option (W × W × W)) (st : W) : W × W :=
  match parsed with
  | none => ([],encodeTuple [[],[],st])
  | some (l,r,d) => (encodeTuple [l,r],encodeTuple [[true],d,st])
theorem layout (T : ℕ) (q st : W) (h : q.length≤T) : load.run (ld [2,35] [st,q])=v0 T q st := by
  funext i;by_cases a : i=2 <;> by_cases b : i=39 <;> by_cases c : i=35 <;> simp_all [load,run_seq,run_prim,Prim.apply,ld,updApp,v0,lv,Function.update_apply,List.take_of_length_le (show q.length≤T+1 by omega)]
theorem shape (p : Params) (N : ℕ) : (body p N).LoopFree ∧ (body p N).CoinFree := by
  have f := OneAssociatedGatedExchange.shapes p N
  have g : (pack N).LoopFree ∧ (pack N).CoinFree := ⟨⟨lf_frmL ..,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩
  exact ⟨⟨f.1,⟨lf_rdL ..,lf_frmL ..,g.1⟩,g.1⟩,Bool.and_eq_true_iff.mpr ⟨f.2.1,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,g.2⟩⟩,g.2⟩⟩⟩
theorem loaded (p : Params) (N : ℕ) : (load ⨾ body p N).LoopFree ∧ (load ⨾ body p N).CoinFree :=
  ⟨⟨⟨trivial,trivial⟩,(shape ..).1⟩,Bool.and_eq_true_iff.mpr ⟨rfl,(shape ..).2⟩⟩
theorem packed (N : ℕ) (s : Store 42) (tag d st req : W) (ht : s 28=tag) (hd : s 5=d) (hs : s 2=st) (hq : s 6=req)
    (zero : s 21=[]) (last : s 41=[]) (bt : tag.length≤N) (bd : d.length≤N) (bs : st.length≤N) (br : req.length≤4*N+2) :
    (pack N).run s 41=encodeTuple [req,encodeTuple [tag,d,st]] := by
  rw [pack,run_seq,run_frmL_full 21 N [28,5,2] s (by decide) (by decide) (by simp [ht,hd,hs,bt,bd,bs]),
    run_frmL_full 41 (8*N+4) [6,21] _ (by decide) (by decide) (by simp [clrL,ht,hd,hs,hq,zero,GGM.length_encodeTuple'];omega)]
  simp [clrL,ht,hd,hs,hq,zero,last]
theorem law (p : Params) (N : ℕ) (q : W) (cs : List W) (hq : q.length≤N) (hs : (encodeTuple cs).length≤N) :
    let x := fields (OneAssociatedSemantic.parse p q cs) (encodeTuple cs)
    (machine p N).run (encodeTuple [encodeTuple cs,q])=PMF.pure (encodeTuple [x.1,x.2]) := by
  intro x
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (loaded ..).1 (loaded ..).2 _ _ _ rfl
    (by simp;omega) (by rw [PRFMAC.length_two];omega),run_seq,layout N q _ hq,body,run_seq,OneAssociatedHostGate.beforeLaw p N q cs hq]
  apply congrArg PMF.pure
  cases e : OneAssociatedSemantic.parse p q cs with
  | none =>
    simpa [x,e,fields,run_ifBit,OneAssociatedHostGate.before,lv,EtMM.flagW,hd] using
      packed N (OneAssociatedHostGate.before false q (encodeTuple cs)) [] [] (encodeTuple cs) []
        rfl rfl rfl rfl rfl rfl (by simp) (by simp) hs (by simp)
  | some v =>
    obtain ⟨l,r,d⟩ := v
    have qe := OneAssociatedSigningInline.canonical p q cs l r d e
    have len : l.length≤N ∧ r.length≤N ∧ d.length≤N := by rw [qe] at hq;simp [GGM.length_encodeTuple'] at hq;omega
    let a := OneAssociatedHostGate.before true q (encodeTuple cs)
    simp only [run_ifBit,Option.isSome_some,show hd (a 28)=true from rfl,ite_true]
    change (success N).run a 41=_
    rw [success,run_seq,run_rdL (by decide) (N+1) [3,4,5] [l,r,d] [] a rfl (by decide) (by decide)
      (by simp;omega) (by simpa [a,OneAssociatedHostGate.before] using qe) rfl,run_seq,
      run_frmL_full 6 N [3,4] _ (by decide) (by decide) (by simp [updApp,a,OneAssociatedHostGate.before,lv,len])]
    have pos : 1≤N := by rw [qe] at hq;simp [GGM.length_encodeTuple'] at hq;omega
    simp only [x,e,fields]
    apply packed N _ [true] d (encodeTuple cs) (encodeTuple [l,r]) <;>
      simp [clrL,updApp,a,OneAssociatedHostGate.before,lv,EtMM.flagW,len,hs,GGM.length_encodeTuple' [l,r]] <;> try omega
theorem cost (p : Params) (N : ℕ) :
    (machine p N).cost≤KM*(1024*(N+1)+OneAssociatedSigningCost.tests (OneAssociatedAdmission.casesFor p))^2 := by
  have h := OneAssociatedSigningCost.scan (OneAssociatedAdmission.casesFor p)
  have k := pcount_keepP [2,28,40]
  apply (cost_parseM_le _ (loaded ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [load,body,success,pack,OneAssociatedHostGate.first,pcount,pcount_rdL,pcount_frmL];omega
end Foundations.OneAssociatedPrivacyRequest
