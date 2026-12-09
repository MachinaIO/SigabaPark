import Definitions.Def_Foundations_Yao_RealMasks

/-! Truncating XOR of unequal-length masks on the handler's tapes. The
primitive PRF's decoded output and the prefetched host prefix may be empty. -/
namespace Foundations.Yao.HybridXor
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog

def write (a b o : Fin 42) : Prog 42 :=
  .ifBit a (.ifBit b (.prim (.snoc o false)) (.prim (.snoc o true)))
    (.ifBit b (.prim (.snoc o true)) (.prim (.snoc o false)))

def zip (a b o : Fin 42) : ℕ → Prog 42
  | 0 => nop o
  | n+1 => .ifBlank a (nop o) (.ifBlank b (nop o)
      (write a b o ⨾ .prim (.tail a) ⨾ .prim (.tail b) ⨾ zip a b o n))

theorem run_write (a b o : Fin 42) (s : Store 42) :
    run (write a b o) s = Function.update s o (s o ++ [xor (hd (s a)) (hd (s b))]) := by
  cases ha : hd (s a) <;> cases hb : hd (s b) <;> simp [write,run_ifBit,run_prim,Prim.apply,ha,hb]

theorem run_zip (a b o : Fin 42) (hab : a ≠ b) (hao : a ≠ o) (hbo : b ≠ o)
    (n : ℕ) (s : Store 42) (ha : (s a).length ≤ n) :
    run (zip a b o n) s o = s o ++ xorW (s a) (s b) ∧
    ∀ i, i ≠ a → i ≠ b → i ≠ o → run (zip a b o n) s i = s i := by
  induction n generalizing s with
  | zero => simp_all [zip,xorW]
  | succ n ih =>
    cases hA : s a with
    | nil => simp [zip,run_ifBlank,hA,xorW]
    | cons x xs =>
      cases hB : s b with
      | nil => simp [zip,run_ifBlank,hA,hB,xorW]
      | cons y ys =>
        let s' := Function.update (Function.update (Function.update s o (s o ++ [xor x y])) a xs) b ys
        have h₁ : s' a = xs := by simp [s',hab]
        have h₂ : s' b = ys := by simp [s']
        have ho : s' o = s o ++ [xor x y] := by simp [s',hao.symm,hbo.symm]
        have htail : xs.length ≤ n := by simpa [hA] using ha
        have hstep : Prim.apply (.tail b) (Prim.apply (.tail a) (run (write a b o) s)) = s' := by
          simp [run_write,s',Prim.apply,hab.symm,hao,hbo,hA,hB]
        simp only [zip,run_ifBlank,hA,hB,List.cons_ne_nil,ite_false,run_seq,run_prim,hstep]
        obtain ⟨h,h'⟩ := ih s' (by simpa [h₁] using htail)
        refine ⟨by simpa [h₁,h₂,ho,xorW,List.append_assoc] using h,?_⟩
        intro i hi hj hk; simpa [s',hi,hj,hk] using h' i hi hj hk

theorem shape_zip (a b o : Fin 42) (n : ℕ) :
    (zip a b o n).LoopFree ∧ (zip a b o n).CoinFree ∧ pcount (zip a b o n) = 13*n+1 := by
  induction n with
  | zero => exact ⟨trivial,rfl,rfl⟩
  | succ n ih =>
    refine ⟨⟨trivial,trivial,⟨⟨trivial,trivial⟩,trivial,trivial⟩,trivial,trivial,ih.1⟩,?_,?_⟩
    · have h := ih.2.1
      simp_all [zip,write,nop,Prog.CoinFree,coinFreeB]
    · simp [zip,write,nop,pcount,ih.2.2];ring

end Foundations.Yao.HybridXor
