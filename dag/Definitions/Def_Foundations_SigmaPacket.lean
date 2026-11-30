import Definitions.Def_Foundations_LamportCanonU
import Definitions.Def_Foundations_GlueP_Bounded

/-! # Fixed-width Sigma inputs on adversarial bit strings

The field patterns can pin protocol parameters to constants or leave the
payload bits unrestricted. The machine preserves a matching tuple and maps
every other input to a caller-specified rejection packet. It reads one cell
past the expected length to detect an arbitrary trailing suffix. -/
namespace Foundations.SigmaPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing LamportCanonU GlueP
abbrev W := List Bool
def layout : List Pattern → Pattern
  | [] => []
  | p::ps => framePat p ++ layout ps

theorem layout_iff (ps : List Pattern) (w : W) :
    FitsWord (layout ps) w ↔ ∃ ws, w=encodeTuple ws ∧ List.Forall₂ FitsWord ps ws := by
  induction ps generalizing w with
  | nil =>
    constructor
    · intro h; exact ⟨[],h,.nil⟩
    · rintro ⟨_,rfl,h⟩; cases h; rfl
  | cons p ps ih =>
    rw [layout,match_append]
    constructor
    · rintro ⟨_,_,rfl,ha,hb⟩
      obtain ⟨a,rfl,hpa⟩ := (match_frame ..).mp ha
      obtain ⟨as,rfl,hrest⟩ := (ih _).mp hb
      exact ⟨a::as,(encodeTuple_cons ..).symm,.cons hpa hrest⟩
    · rintro ⟨_,rfl,h⟩
      cases h with
      | cons ha hb =>
        exact ⟨_,_,encodeTuple_cons ..,(match_frame ..).mpr ⟨_,rfl,ha⟩,(ih _).mpr ⟨_,rfl,hb⟩⟩

theorem matches_length (p : Pattern) (w : W) (h : FitsWord p w) : w.length=p.length := by
  induction p generalizing w with
  | nil => change w=[] at h; simp [h]
  | cons a p ih => cases w with
    | nil => contradiction
    | cons b w => simp [ih _ h.2]

theorem literal (v w : W) : FitsWord (v.map some) w ↔ w=v := by
  induction v generalizing w with
  | nil => rfl
  | cons a v ih => cases w <;> simp [FitsWord,ih,eq_comm]

def code (p : Pattern) (bad : W) : Prog 42 :=
  .prim (.copy 30 0) ⨾ test p ⨾ .ifBit 41 (.prim (.copy 41 0)) (putW 41 bad)

noncomputable def machine (p : Pattern) (bad : W) := boundedM (code p bad) p.length

theorem shape (p : Pattern) (bad : W) : (code p bad).LoopFree ∧ (code p bad).CoinFree := by
  refine ⟨⟨trivial,lf_test _,trivial,loopFree_putW ..⟩,?_⟩
  have h := cf_test p
  have g := coinFree_putW (41 : Fin 42) bad
  simpa [code,CoinFree,coinFreeB] using And.intro h g

theorem test_other (p : Pattern) (s : Store 42) : run (test p) s 0=s 0 := by
  induction p generalizing s with
  | nil => by_cases h : s 30=[] <;> simp [test,run_ifBlank,h,acceptP,failP,run_putW,run_prim,Prim.apply]
  | cons a p ih =>
    cases a with
    | none => by_cases h : s 30=[] <;> simp [test,run_ifBlank,h,failP,run_seq,ih,run_prim,Prim.apply]
    | some a =>
      cases a <;> by_cases h : s 30=[] <;> by_cases g : hd (s 30)=true <;>
        simp [test,run_ifBlank,run_ifBit,h,g,failP,run_seq,ih,run_prim,Prim.apply]

open Classical in
theorem run_packet (p : Pattern) (bad w : W) :
    (machine p bad).run w = PMF.pure (if _ : FitsWord p w then w else bad) := by
  classical
  let v := w.take (p.length+1)
  let s := Function.update (inputStore (0:Fin 42) v) 30 v
  have h30 : s 30=v := by simp [s]
  have h0 : s 0=v := by simp [s,inputStore]
  have hv : FitsWord p v ↔ FitsWord p w := by
    by_cases h : w.length≤p.length+1
    · simp [v,List.take_of_length_le h]
    · have l : v.length=p.length+1 := by simp [v,Nat.min_eq_left (by omega : p.length+1≤w.length)]
      constructor <;> intro h' <;> have := matches_length _ _ h' <;> omega
  rw [machine,run_boundedM _ (shape ..).1 (shape ..).2]
  change PMF.pure (run (.ifBit 41 (.prim (.copy 41 0)) (putW 41 bad)) (run (test p) s) 41) = _
  have ht := test_correct p s
  rw [h30,hv] at ht
  by_cases h : FitsWord p w
  · have eq : v=w := List.take_of_length_le (by have := matches_length _ _ h;omega)
    simp [run_ifBit,(ht.1.mpr h),hd,run_prim,Prim.apply,test_other,h0,eq,h]
  · simp [run_ifBit,ht.2.mpr h,hd,run_putW,h]

theorem uniform : ∃ K d : ℕ, ∀ (p : Pattern) (bad : W),
    (machine p bad).cost ≤ K*(p.length+bad.length+1)^d := by
  refine ⟨(GGMHM.KM+6*3^42*65*241)*100,2,fun p bad => ?_⟩
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  rw [show 100=10^2 by decide, Nat.mul_assoc _ (10^2),←Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := count_test p
  simp [code,pcount,pcount_putW]
  omega

end Foundations.SigmaPacket
