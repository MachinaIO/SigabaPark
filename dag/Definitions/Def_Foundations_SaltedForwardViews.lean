import Definitions.Def_Foundations_SaltedForgeryTape
import Definitions.Def_Foundations_HashSign_SCostKit

/-! # Tape views for a salted signing-query reduction

The signing-query handler checks the original message length before sending
a base signing request. It saves the private salt on a working tape and
frames it with the host's bounded signature response. -/
namespace Foundations.SaltedForwardViews
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open HashSignS EtMM EtMR ElGamalM SchnorrIDR NumberKit GlueP GGMHM
open SaltedSignatureTape (W)

def first (lens : List ℕ) : Prog 42 :=
  .prim (.copy 16 39) ⨾ msgChk lens ⨾ .prim (.copy 40 39) ⨾ keepP [28,40]

def route (N lim : ℕ) : Prog 42 :=
  rdL 41 8 (N+1) [3,4] ⨾ frmL 36 N [3] ⨾ emitW 36 (List.replicate lim true) ⨾
  .prim (.snoc 29 true) ⨾ keepP [4,29,36]

def second (N lim : ℕ) : Prog 42 := .ifBit 28 (route N lim) (keepP [])
def finish (N : ℕ) : Prog 42 := frmL 1 N [37,4] ⨾ keepP [1]

def before (flag : Bool) (q : W) : Store 42 := Function.update (Function.update (fun _ => []) 28 (EtMM.flagW flag)) 40 q
def ready (r req : W) : Store 42 := Function.update (vQ [] req) 4 r

theorem firstLaw (lens : List ℕ) (T : ℕ) (q : W) (hq : q.length≤T) :
    run (first lens) (v0 T q []) = before (decide (q.length∈lens)) q := by
  let a := Prim.apply (.copy 16 39) (v0 T q [])
  have hq' : q.take (T+1)=q := List.take_of_length_le (by omega)
  obtain ⟨hf,_,hr⟩ := run_msgChk lens a false (by rfl) (by rfl)
  simp only [first,run_seq,run_prim]
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · simpa [before,a,Prim.apply,lv,hq'] using hf
    · simpa [before,a,Prim.apply,lv,hq'] using hr 39 (by decide) (by decide) (by decide) (by decide)
  · intro i hi; simp [before,Function.update_apply] at *; grind

theorem routeLaw (N lim : ℕ) (q r x : W) (hr : r.length≤N) (hx : x.length≤N) :
    run (route N lim) (Function.update (before true q) 41 (encodeTuple [x,r])) =
      ready r (MultiTapeTM.frame x ++ List.replicate lim true) := by
  simp only [route,run_seq,run_prim]
  rw [run_rdL (by decide) (N+1) [3,4] [x,r] [] _ rfl (by decide) (by decide)
      (by simp;omega) (by simp) (by rfl)]
  rw [run_frmL_full 36 N [3] _ (by decide) (by decide) (by simp [updApp,before];exact hx),run_emitW]
  apply keep_eq
  · intro i hi; simp at hi
    rcases hi with rfl|rfl|rfl <;> simp [ready,Prim.apply,vQ,clrL,updApp,before,encodeTuple_single]
  · intro i hi; simp [ready,vQ,Function.update_apply] at *; grind

theorem secondLaw (N lim : ℕ) (fl : Bool) (q r x : W) (hr : r.length≤N) (hx : x.length≤N) :
    run (second N lim) (Function.update (before fl q) 41 (encodeTuple [x,r])) =
      if fl then ready r (MultiTapeTM.frame x ++ List.replicate lim true) else lv [] [] := by
  cases fl
  · funext i; simp [second,run_ifBit,EtMM.flagW,before,run_keepP,lv]
  · simpa [second,run_ifBit,before,EtMM.flagW] using routeLaw N lim q r x hr hx

theorem finishLaw (N : ℕ) (req r sig : W) (hr : r.length≤N) (hs : sig.length≤N) :
    run (finish N) (Function.update (ready r req) 37 sig) = lv (encodeTuple [sig,r]) [] := by
  simp only [finish,run_seq]
  rw [run_frmL_full 1 N [37,4] _ (by decide) (by decide) (by simp [ready,vQ,hr,hs])]
  apply keep_eq
  · intro i hi; simp at hi; subst i; simp [lv,ready,vQ]
  · intro i hi; simp [lv] at *; grind

theorem shapes (lens : List ℕ) (N lim : ℕ) : (first lens).LoopFree ∧ (first lens).CoinFree ∧
    (second N lim).LoopFree ∧ (second N lim).CoinFree ∧ (finish N).LoopFree ∧ (finish N).CoinFree := by
  have h1 := cf_msgChk lens
  have h2 := cf_keepP [28,40]
  have h3 := cf_rdL (41 : Fin 42) 8 (N+1) [3,4]
  have h4 := cf_frmL (36 : Fin 42) N [3]
  have h5 := coinFree_emitW (36 : Fin 42) (List.replicate lim true)
  have h6 := cf_keepP [4,29,36]
  have h7 := cf_keepP []
  have h8 := cf_frmL (1 : Fin 42) N [37,4]
  have h9 := cf_keepP [1]
  refine ⟨⟨trivial,lf_msgChk _,trivial,lf_keepP _⟩,?_,⟨⟨lf_rdL ..,lf_frmL ..,DHM.lf_emitW ..,trivial,lf_keepP _⟩,lf_keepP _⟩,?_,⟨lf_frmL ..,lf_keepP _⟩,?_⟩ <;>
    simp_all [first,second,route,finish,CoinFree,coinFreeB]

end Foundations.SaltedForwardViews
