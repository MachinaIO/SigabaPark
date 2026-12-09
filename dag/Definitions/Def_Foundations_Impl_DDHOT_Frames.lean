import Definitions.Def_Foundations_Impl_DDHOT_WrapperTape

/-! # Framing fixed-width group registers without consuming them -/
namespace Foundations.DDHOT.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing
open SchnorrM SchnorrM.SchnorrImpl DHM NumberKit ElGamalM ElGamalM.ElG

def appendFrame (o j : Fin 42) (n : ℕ) : Prog 42 :=
  .prim (.copy 31 j) ⨾ outG o 31 n ⨾ .prim (.clear 31)

theorem run_appendFrame {o j : Fin 42} (ho : (31:Fin 42) ≠ o) (n : ℕ)
    (s : Store 42) (h31 : s 31 = []) (hn : n ≤ (s j).length) :
    run (appendFrame o j n) s = Function.update s o (s o ++ MultiTapeTM.frame ((s j).take n)) := by
  simp only [appendFrame,run_seq,run_prim,Prim.apply]
  rw [run_outG ho _ _ (by simpa using hn)]
  funext k
  by_cases h : k = 31
  · subst k; simp [Function.update_apply,ho,h31]
  · simp [Function.update_apply, h, ho.symm]

def packFrames (o : Fin 42) : List (Fin 42 × ℕ) → Prog 42
  | [] => Prog.nop o
  | (j,n)::xs => appendFrame o j n ⨾ packFrames o xs

theorem run_packFrames {o : Fin 42} (ho : (31:Fin 42) ≠ o)
    (xs : List (Fin 42 × ℕ)) (s : Store 42) (h31 : s 31 = [])
    (hs : ∀ a ∈ xs, a.1 ≠ o ∧ a.2 ≤ (s a.1).length) :
    run (packFrames o xs) s = Function.update s o
      (s o ++ encodeTuple (xs.map fun a => (s a.1).take a.2)) := by
  induction xs generalizing s with
  | nil => simp [packFrames, encodeTuple_nil, Function.update_eq_self]
  | cons a xs ih =>
    obtain ⟨j,n⟩ := a
    have h := hs (j,n) (by simp)
    rw [packFrames,run_seq,run_appendFrame ho _ _ h31 h.2, ih _ (by simp [ho,h31])]
    · simp only [Function.update_self,Function.update_idem,List.map_cons,encodeTuple_cons,
        List.append_assoc]
      congr 4
      apply List.map_congr_left
      intro a ha
      rw [Function.update_of_ne (hs a (List.mem_cons_of_mem _ ha)).1]
    · intro a ha
      have hz := hs a (List.mem_cons_of_mem _ ha)
      simpa [Function.update_of_ne hz.1] using hz

theorem lf_packFrames (o : Fin 42) : ∀ xs, (packFrames o xs).LoopFree
  | [] => trivial
  | (j,n)::xs => ⟨⟨trivial,lf_outG ..,trivial⟩,lf_packFrames o xs⟩

theorem cf_packFrames (o : Fin 42) : ∀ xs, (packFrames o xs).CoinFree
  | [] => by rfl
  | (j,n)::xs => cf_seq (cf_seq (by rfl) (cf_seq (cf_outG ..) (by rfl))) (cf_packFrames o xs)

theorem count_packFrames (o : Fin 42) : ∀ xs, pcount (packFrames o xs) =
    (xs.map (fun a => 3*a.2+5)).sum + 1
  | [] => by rfl
  | (j,n)::xs => by
    simp only [packFrames,appendFrame,pcount,pcount_outG,count_packFrames,List.map_cons,List.sum_cons]
    omega

end Foundations.DDHOT.Tape
