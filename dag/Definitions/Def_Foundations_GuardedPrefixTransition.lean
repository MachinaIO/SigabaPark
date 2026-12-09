import Definitions.Def_Foundations_GuardedPrefixMachine

/-! # Routing a guarded prefix query and extending its private history (Theorem 6.9)
The empty output suppresses the host query. A clean output frames the real
request and the extended history, including when the real request is empty. -/
namespace Foundations.GuardedPrefixTransition
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
open GuardedPrefixHistory (history words bit)
open GuardedPrefixTape (W)

def pass (C : ℕ) : Prog 42 :=
  .prim (.copy 6 4) ⨾ frmN 7 3 C ⨾ frmN 7 4 C ⨾ appendP 7 5 C ⨾
  frmN 41 6 C ⨾ frmN 41 7 (5*C+2)
def route (C : ℕ) : Prog 42 := .ifBit 1 (.prim (.clear 41))
  (.ifBit 2 (.prim (.clear 41)) (pass C))

theorem flags (C : ℕ) : (route C).LoopFree ∧ (route C).CoinFree := by
  refine ⟨⟨trivial,trivial,trivial,lf_frmN ..,lf_frmN ..,loopFree_appendP ..,lf_frmN ..,lf_frmN ..⟩,?_⟩
  have a := cf_frmN (7:Fin 42) 3 C
  have b := cf_frmN (7:Fin 42) 4 C
  have c := coinFree_appendP (7:Fin 42) 5 C
  have d := cf_frmN (41:Fin 42) 6 C
  have e := cf_frmN (41:Fin 42) 7 (5*C+2)
  simp only [CoinFree] at *
  simp [route,pass,coinFreeB,a,b,c,d,e]

theorem pass_law (C : ℕ) (s : Store 42) (q e h : W) (hq : s 3=q) (he : s 4=e) (hh : s 5=h)
    (z : s 7=[]) (out : s 41=[]) (a : q.length≤C) (b : e.length≤C) (c : h.length≤C) :
    (pass C).run s 41=encodeTuple [e,MultiTapeTM.frame q++MultiTapeTM.frame e++h] := by
  simp only [pass,run_seq,run_prim]
  rw [run_frmN (o:=7) (a:=3) (by decide) C _ (by simpa [Prim.apply,hq] using a),
    run_frmN (o:=7) (a:=4) (by decide) C _ (by simpa [Prim.apply,he] using b),run_appendP (by decide),
    run_frmN (o:=41) (a:=6) (by decide) C _ (by simpa [Prim.apply,he] using b),
    run_frmN (o:=41) (a:=7) (by decide) (5*C+2) _ (by
      simp [Prim.apply,hq,he,hh,z,List.take_of_length_le c,MultiTapeTM.length_frame];omega)]
  simp [Prim.apply,hq,he,hh,z,out,List.take_of_length_le c,encodeTuple_cons,encodeTuple_nil]

noncomputable def machine (C : ℕ) := parseM [1,2,3,4,5] (route C) (C+2) (10*C+12)

theorem law (C : ℕ) (closed : Bool) (q e : W) (xs : List (W × W))
    (a : q.length≤C) (b : e.length≤C) (c : (history xs).length≤C) :
    (machine C).cost≤KM*(10*C+12+5*(8*(C+2)+2)+(route C).pcount+2)^2 ∧
    (machine C).run (encodeTuple [[closed],[bit q e xs],q,e,history xs])=
      PMF.pure (if closed || bit q e xs then [] else encodeTuple [e,history ((q,e)::xs)]) := by
  refine ⟨cost_parseM_le _ (flags ..).1 _ _,?_⟩
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl|rfl|rfl <;> (first | omega | simp only [List.length_cons,List.length_nil] <;> omega))
    (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  rw [route,run_ifBit]
  cases closed <;> cases h : bit q e xs <;>
    simp [ld,updApp,hd,run_ifBit,run_prim,Prim.apply,h] <;>
    apply (pass_law C _ q e (history xs) (by simp [ld,updApp]) (by simp [ld,updApp])
      (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) a b c).trans <;>
    simp [history,words,encodeTuple_cons]
end Foundations.GuardedPrefixTransition
