import Definitions.Def_Foundations_Yao_PrepWriter
import Definitions.Def_Foundations_ShamirRoot

/-! # Routing variable-width cascade packet fields

Routes parse a tuple and serialize a new tuple, including nested frames and
a test for a blank saved state. A carried stage executes a closed randomized
subroutine on the first field and retains the remaining fields verbatim.
-/
namespace Foundations.Cascade.PacketRoute
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM
open Yao.PrepWriter ShamirRoot

def blank (r : Fin 40) (a b : Writer) : Writer where
  value := fun e => if e r=[] then a.value e else b.value e
  bound := a.bound+b.bound+1
  code := fun d => .ifBlank (port r) (a.code d) (b.code d)
  run_code := by
    intro d s hs
    by_cases h : s (port r) = [] <;> simp [run_ifBlank,h,a.run_code _ _ hs,b.run_code _ _ hs,env]
  lf := fun d => ⟨a.lf d,b.lf d⟩
  cf := fun d => Bool.and_eq_true_iff.mpr ⟨a.cf d,b.cf d⟩
  count := by
    intro d
    simp only [pcount]
    have ha := a.count d
    have hb := b.count d
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]; exact Nat.add_le_add (Nat.add_le_add ha hb) (Nat.le_add_left 1 _)

def field (N : ℕ) (r : Fin 40) := slice r 0 N

noncomputable def route (N : ℕ) (ins : List (Fin 42)) (w : Writer) : Stage :=
  ⟨parseM ins (w.code 0) (N+1) N,KM*(N+ins.length*(8*(N+1)+2)+2*w.bound+2)^2,by
    apply (cost_parseM_le _ (w.lf _) _ _).trans
    gcongr
    simpa using w.count 0⟩

theorem ld_other {j : Fin 42} (ins : List (Fin 42)) (ws : List Word) (hn : j∉ins) :
    ld ins ws j=[] := by
  suffices ∀ s : Store 42, updApp s ins ws j=s j from this _
  induction ins generalizing ws with
  | nil => simp [updApp]
  | cons a as ih =>
    cases ws with
    | nil => simp [updApp]
    | cons v vs =>
      intro s
      simp only [List.mem_cons,not_or] at hn
      rw [updApp,ih vs hn.2,Function.update_of_ne hn.1]

theorem field_len (ws : List Word) (v : Word) (hv : v∈ws) : v.length ≤ (encodeTuple ws).length := by
  induction ws with
  | nil => simp at hv
  | cons w ws ih =>
    rcases List.mem_cons.mp hv with rfl|h
    · simp [encodeTuple_cons];omega
    · exact (ih h).trans (by simp [encodeTuple_cons])

theorem route_run (N : ℕ) (ins : List (Fin 42)) (ws : List Word) (w : Writer) (hr : Reserved ins)
    (h40 : (40 : Fin 42)∉ins) (h41 : (41 : Fin 42)∉ins) (hl : ins.length=ws.length)
    (hi : (encodeTuple ws).length≤N) :
    (route N ins w).M.run (encodeTuple ws) = PMF.pure (w.value (env (ld ins ws))) := by
  rw [route,run_parseM _ hr _ (w.lf _) (w.cf _) _ _ _ hl
    (fun v hv => Nat.lt_succ_of_le ((field_len ws v hv).trans hi)) hi,w.run_code _ _ (ld_other _ _ h40)]
  simp [put,Yao.QueryBytes.enc_zero,ld_other _ _ h41]

theorem first_run (N : ℕ) (a : Stage) (x : Word) (tail : List Word)
    (hl : (encodeTuple (x::tail)).length≤N) :
    (first N a).M.run (encodeTuple (x::tail)) = (a.M.run x).map (fun z => encodeTuple (z::tail)) := by
  rw [first,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa only [encodeTuple_cons] using hl)]
  rfl

end Foundations.Cascade.PacketRoute
