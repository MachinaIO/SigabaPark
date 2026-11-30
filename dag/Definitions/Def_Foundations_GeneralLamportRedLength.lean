import Definitions.Def_Foundations_GeneralLamportNative
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! Serialize a signing-query validity bit for any declared finite set of
message lengths. The decision tree has one branch for each possible length up
to the public limit, and accepts or rejects the empty message explicitly. -/
namespace Foundations.GeneralLamport.Native.QueryLength
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP Yao.PrepWriter Yao.QueryBytes

def short (ds : List Bool) (l : ℕ) := ds.getD l false

def emit (d : ℕ) (b : Bool) : Prog 42 := .prim (.clear 40) ⨾ (lit [b]).code d

def check (d : ℕ) : List Bool → Prog 42
  | [] => emit d false
  | b::bs => .ifBlank 40 (emit d b) (.prim (.tail 40) ⨾ check d bs)

theorem check_run (d : ℕ) (ds : List Bool) (s : Store 42) :
    run (check d ds) s=put (Function.update s 40 []) (enc d [short ds (s 40).length]) := by
  induction ds generalizing s with
  | nil => simp [check,emit,run_seq,run_prim,Prim.apply,lit,NumberKit.run_emitW,short,put]
  | cons b ds ih =>
    cases hs : s 40 with
    | nil => simp [check,run_ifBlank,hs,short,emit,run_seq,run_prim,Prim.apply,lit,NumberKit.run_emitW,put]
    | cons x xs =>
      simp [check,run_ifBlank,hs,run_seq,run_prim,Prim.apply,ih,short,Function.update_idem,List.getD_cons_succ]

theorem flags (d : ℕ) (ds : List Bool) : (check d ds).LoopFree ∧ (check d ds).CoinFree := by
  have fl (b : Bool) : (emit d b).LoopFree := ⟨trivial,(lit [b]).lf _⟩
  have fc (b : Bool) : (emit d b).CoinFree := Bool.and_eq_true_iff.mpr ⟨rfl,(lit [b]).cf _⟩
  induction ds with
  | nil => exact ⟨fl _,fc _⟩
  | cons b ds ih =>
    exact ⟨⟨fl _,trivial,ih.1⟩,Bool.and_eq_true_iff.mpr ⟨fc _,Bool.and_eq_true_iff.mpr ⟨rfl,ih.2⟩⟩⟩

theorem count (d : ℕ) (ds : List Bool) : (check d ds).pcount≤(2^d+1)*(5*(ds.length+1)) := by
  have e (b : Bool) : (emit d b).pcount≤1+(2^d+1)*2 := Nat.add_le_add_left ((lit [b]).count d) 1
  have hp : 0<2^d := by positivity
  induction ds with
  | nil => simpa [check] using (e false).trans (by simp;omega : 1+(2^d+1)*2≤(2^d+1)*(5*(([]:List Bool).length+1)))
  | cons b ds ih =>
    simp only [check,pcount,List.length_cons]
    have := e b
    rw [Nat.mul_succ 5, Nat.mul_add]
    omega

def writer (r : Fin 40) (ds : List Bool) : Writer where
  value := fun e => [short ds (e r).length]
  bound := 5*(ds.length+1)+1
  code := fun d => .prim (.copy 40 (port r)) ⨾ check d ds
  run_code := by
    intro d s hs
    simp [run_seq,run_prim,Prim.apply,check_run,Function.update_idem,env,← hs]
  lf := fun d => ⟨trivial,(flags d ds).1⟩
  cf := fun d => Bool.and_eq_true_iff.mpr ⟨rfl,(flags d ds).2⟩
  count := by
    intro d
    change 1+_ ≤ _*(5*(ds.length+1)+1)
    rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (1:ℕ)];exact Nat.add_le_add (count d ds) (Nat.le_add_left 1 _)

def bits (a : Config) := (List.range (a.v+1)).map (fun n => decide (n∈a.q.msgLens))

theorem bit (a : Config) (m : List Bool) :
    short (bits a) m.length=decide (Signature.IsMsg a.q m) := by
  by_cases h : m.length<a.v+1
  · rw [short,List.getD_eq_getElem _ _ (by simpa [bits] using h : m.length<(bits a).length)]
    simp [bits,Signature.IsMsg,HasLen];rfl
  · have hn : ¬ Signature.IsMsg a.q m := fun hm => h (Nat.lt_succ_of_le (a.bounded m hm))
    have hl : (bits a).length≤m.length := by simp [bits];omega
    rw [short,List.getD_eq_default _ _ hl,decide_eq_false hn]

end Foundations.GeneralLamport.Native.QueryLength
