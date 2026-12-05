import Definitions.Def_Foundations_ThresholdGSPrivateMachine
import Definitions.Def_Foundations_HashSign_SProgs

/-! Private setup stores the two coefficient vectors followed by the adversary's view.
The fetch port returns only the third field and clears its work tapes. -/
namespace Foundations.ThresholdBLSViewPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP ElGamalM
open ThresholdSetupPacket (table)
abbrev W := List Bool
def readP (n : ℕ) : Prog 42 := .prim (.copy 5 2) ⨾ rdL 5 39 (n+1) [6,7,4]
def program (n : ℕ) : Prog 42 := readP n ⨾ NumberKit.moveN 1 4 n ⨾ .prim (.clear 4) ⨾ .prim (.clear 5) ⨾
  .prim (.clear 6) ⨾ .prim (.clear 7) ⨾ .prim (.clear 39)
def result (n : ℕ) (q s : W) := ((readP n).run (table q [] s) 4).take n
theorem result_length (n : ℕ) (q s : W) : (result n q s).length≤n := List.length_take_le ..

theorem other (n : ℕ) (q s : W) (i : Fin 42) (h4 : i≠4) (h5 : i≠5) (h6 : i≠6) (h7 : i≠7) (h39 : i≠39) :
    (readP n).run (table q [] s) i=table q [] s i := by
  simp only [readP,rdL,run_seq,run_nop,HashSignS.run_rdN_other h4 h5 h39,
    HashSignS.run_rdN_other h7 h5 h39,HashSignS.run_rdN_other h6 h5 h39,run_prim,Prim.apply,
    Function.update_of_ne h5]

theorem law (n : ℕ) (q s : W) : (program n).run (table q [] s)=table q (result n q s) s := by
  let u := (readP n).run (table q [] s)
  have keep := other n q s
  have blank : u 1=[] := keep 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [program,run_seq,NumberKit.run_moveN (by decide : (1:Fin 42)≠4),run_prim,Prim.apply]
  funext i
  by_cases a : i=4
  · subst i;rfl
  by_cases b : i=5
  · subst i;rfl
  by_cases c : i=6
  · subst i;rfl
  by_cases e : i=7
  · subst i;rfl
  by_cases f : i=39
  · subst i;rfl
  by_cases v : i=1
  · subst i
    change u 1++result n q s=result n q s
    rw [blank,List.nil_append]
  · simp only [Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c,Function.update_of_ne e,
      Function.update_of_ne f,Function.update_of_ne v,keep i a b c e f]
    have nv : i.val≠1 := fun eq => v (Fin.ext eq)
    simp [table,Inline.layout,nv]

theorem flags (n : ℕ) : (program n).LoopFree ∧ (program n).CoinFree := by
  have a := cf_rdL (5:Fin 42) 39 (n+1) [6,7,4]
  have b := NumberKit.coinFree_moveN (1:Fin 42) 4 n
  exact ⟨⟨⟨trivial,lf_rdL ..⟩,RSATDF.Gen.lf_moveN' ..,trivial,trivial,trivial,trivial,trivial⟩,
    by simpa [program,readP,CoinFree,coinFreeB] using And.intro a b⟩

theorem decode (n : ℕ) (q c b v : W) (hc : c.length≤n) (hb : b.length≤n) (hv : v.length≤n) :
    result n q (encodeTuple [c,b,v])=v := by
  let st := table q [] (encodeTuple [c,b,v])
  have h := run_rdL (by decide : (5:Fin 42)≠39) (n+1) [6,7,4] [c,b,v] []
    (Function.update st 5 (encodeTuple [c,b,v])) rfl (by decide) (by decide)
    (by intro x hx; simp at hx;rcases hx with rfl|rfl|rfl <;> omega) (by simp) (by rfl)
  unfold result readP
  simp only [run_seq,run_prim,Prim.apply]
  change ((rdL 5 39 (n+1) [6,7,4]).run (Function.update st 5 (encodeTuple [c,b,v])) 4).take n=_
  rw [h]
  exact List.take_of_length_le hv

end Foundations.ThresholdBLSViewPort
