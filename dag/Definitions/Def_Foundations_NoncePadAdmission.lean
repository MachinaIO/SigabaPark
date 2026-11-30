import Definitions.Def_Foundations_NonceHistoryTape
import Definitions.Def_Foundations_NoncePadCompiler

/-! # Nonce admission and routing to the native nonce-pad compiler (Theorem 7.10)
On canonical signing fields the router tests every prior nonce. A fresh result
frames the pad compiler input and the extended history. A replay yields no job. -/
namespace Foundations.NoncePadAdmission
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
abbrev W := List Bool

def pack (C : ℕ) : Prog 42 :=
  .prim (.copy 6 9) ⨾ appendP 6 3 C ⨾ .prim (.copy 8 9) ⨾ frmN 26 8 C ⨾
  .prim (.copy 27 10) ⨾ appendP 26 27 C ⨾ frmN 25 6 (2*C) ⨾ frmN 25 26 (3*C+1)
def route (C T : ℕ) : Prog 42 := pack C ⨾ NonceHistoryTape.scan (C+1) T ⨾
  .ifBit 41 (.prim (.clear 41)) (.prim (.copy 41 25))

theorem pack_run (C : ℕ) (s : Store 42) (m v h : W) (a : s 3=m) (b : s 9=v) (c : s 10=h)
    (d : s 26=[]) (e : s 25=[]) (hm : m.length≤C) (hv : v.length≤C) (hh : h.length≤C) :
    let t := (pack C).run s
    t 25=encodeTuple [v++m,MultiTapeTM.frame v++h] ∧ t 9=v ∧ t 10=h ∧ t 39=s 39 := by
  simp only [pack,run_seq,run_prim,run_appendP (by decide : (6:Fin 42)≠3),
    run_appendP (by decide : (26:Fin 42)≠27)]
  rw [run_frmN (o:=26) (a:=8) (by decide) C _ (by simpa [Prim.apply,b] using hv),
    run_frmN (o:=25) (a:=6) (by decide) (2*C) _ (by simp [Prim.apply,a,b,List.take_of_length_le hm];omega),
    run_frmN (o:=25) (a:=26) (by decide) (3*C+1) _ (by simp [Prim.apply,b,c,d,List.take_of_length_le hh,MultiTapeTM.length_frame];omega)]
  simp [Prim.apply,a,b,c,d,e,List.take_of_length_le hm,List.take_of_length_le hh,encodeTuple_cons,encodeTuple_nil]

theorem keep (B T : ℕ) (s : Store 42) : (NonceHistoryTape.scan B T).run s 25=s 25 := by
  induction T generalizing s with
  | zero => simp [NonceHistoryTape.scan,run_putW]
  | succ t ih =>
    simp only [NonceHistoryTape.scan,run_ifBlank]
    split
    · simp [run_putW]
    · simp only [run_seq,run_prim,run_ifBit]
      split
      · simp only [run_putW,Function.update_of_ne (by decide : (25:Fin 42)≠41)]
        simp [Prim.apply,run_of_preserves _ (lf_rdN ..) (rdN_preserves (by decide : (25:Fin 42)≠11)
          (by decide : (25:Fin 42)≠10) (by decide : (25:Fin 42)≠39) B)]
      · rw [ih]
        simp [Prim.apply,run_of_preserves _ (lf_rdN ..) (rdN_preserves (by decide : (25:Fin 42)≠11)
          (by decide : (25:Fin 42)≠10) (by decide : (25:Fin 42)≠39) B)]

theorem shape (C T : ℕ) : (route C T).LoopFree ∧ (route C T).CoinFree := by
  have a := coinFree_appendP (6:Fin 42) 3 C
  have b := cf_frmN (26:Fin 42) 8 C
  have c := coinFree_appendP (26:Fin 42) 27 C
  have d := cf_frmN (25:Fin 42) 6 (2*C)
  have e := cf_frmN (25:Fin 42) 26 (3*C+1)
  have f := (NonceHistoryTape.flags (C+1) T).2
  simp only [CoinFree] at *
  simp [route,pack,LoopFree,coinFreeB,loopFree_appendP,lf_frmN,(NonceHistoryTape.flags ..).1,a,b,c,d,e,f]

noncomputable def machine (C T : ℕ) := parseM [3,9,10] (route C T) (C+1) (6*C+3)
theorem law (C T : ℕ) (m v : W) (xs : List W) (hm : m.length≤C) (hv : v.length≤C)
    (hl : (encodeTuple xs).length≤C) (count : xs.length≤T) (each : ∀ x ∈ xs,x.length≤C) :
    (machine C T).cost≤KM*(6*C+3+3*(8*(C+1)+2)+(route C T).pcount+2)^2 ∧
    (machine C T).run (encodeTuple [m,v,encodeTuple xs])=
      PMF.pure (if v∈xs then [] else encodeTuple [v++m,encodeTuple (v::xs)]) := by
  refine ⟨cost_parseM_le _ (shape ..).1 _ _,?_⟩
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl <;> omega) (by rw [PRFMAC.length_three];omega)]
  apply congrArg PMF.pure
  simp only [route,run_seq,run_ifBit]
  have p := pack_run C (ld [3,9,10] [m,v,encodeTuple xs]) m v (encodeTuple xs)
    (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) hm hv hl
  rw [NonceHistoryTape.scan_run _ _ v xs _ p.2.1 p.2.2.1 (by rw [p.2.2.2];simp [ld,updApp]) count
    (fun x hx => Nat.lt_succ_of_le (each x hx))]
  by_cases repeated : v∈xs <;> simp [repeated,hd,run_prim,Prim.apply,keep,p.1,encodeTuple_cons]
end Foundations.NoncePadAdmission
