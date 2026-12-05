import Definitions.Def_Foundations_EncodedPRFBudget
import Definitions.Def_Foundations_CW_Adder
import Definitions.Def_Foundations_IndexedParityTape

/-! # A clean six-tape randomized final-block encoder
Reverse the request, mask its first block, and reverse it back. Both scans have
the public clock bound T and the key occupies exactly its own width in code. -/
namespace Foundations.FinalBlockMaskTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib EncodedPRFForward

def code (k w : W) := (OTP.xorWord w.reverse k.reverse).reverse

def program (T : ℕ) (k : W) : Prog 6 :=
  .prim (.copy 3 0) ⨾ CWA.revN 4 3 T ⨾ putW 3 k.reverse ⨾ .prim (.carry OTP.xorOp 4 3) ⨾
    .prim (.clear 3) ⨾ CWA.revN 5 4 T

theorem flags (T : ℕ) (k : W) : (program T k).LoopFree ∧ (program T k).CoinFree := by
  refine ⟨⟨trivial,CWA.lf_revN ..,loopFree_putW ..,trivial,trivial,CWA.lf_revN ..⟩,?_⟩
  have h1 := CWA.cf_revN (4:Fin 6) 3 T
  have h2 := CWA.cf_revN (5:Fin 6) 4 T
  have h3 := coinFree_putW (3:Fin 6) k.reverse
  simp only [Prog.CoinFree] at *
  simp [program,Prog.coinFreeB, *]

theorem clean_law (T : ℕ) (k : W) : clean (program T k) (code k) T := by
  intro q hq
  have hq' : (OTP.xorWord q.reverse k.reverse).length ≤ T := by simpa using hq
  have fold (a b : W) : (carryOp OTP.xorOp a b).2 = OTP.xorWord a b := rfl
  simp only [program,run_seq,run_prim,Prim.apply,CWA.run_revN (by decide : (4:Fin 6) ≠ 3),
    CWA.run_revN (by decide : (5:Fin 6) ≠ 4),run_putW]
  funext j
  fin_cases j <;> simp [Inline.layout,Function.update_apply,code,List.take_of_length_le hq,
    List.drop_eq_nil_of_le hq,fold,hq,List.take_of_length_le hq',List.drop_eq_nil_of_le hq']

theorem zip (a k : W) (h : a.length=k.length) : OTP.xorWord a k = List.zipWith xor a k := by
  induction a generalizing k with
  | nil => simp
  | cons b a ih => cases k with
    | nil => simp at h
    | cons c k => simp [ih k (by simpa using h)]

theorem aligned (a k pre : W) (h : a.length=k.length) :
    OTP.xorWord (a++pre) k = OTP.xorWord a k ++ pre := by
  induction a generalizing k with
  | nil =>
    obtain rfl : k=[] := List.length_eq_zero_iff.mp h.symm
    simp only [List.nil_append,OTP.xorWord_nil]
    induction pre with
    | nil => rfl
    | cons b bs ih => simp [ih]
  | cons b a ih => cases k with
    | nil => simp at h
    | cons c k => simp [ih k (by simpa using h)]

theorem mask_last (k pre a : W) (h : a.length=k.length) :
    code k (pre++a) = pre ++ OTP.xorWord a k := by
  rw [code,List.reverse_append,aligned _ _ _ (by simpa using h),List.reverse_append,
    List.reverse_reverse,zip _ _ (by simpa using h),List.reverse_zipWith (by simpa using h),zip a k h]
  simp

theorem forwarding {σ : Type} (k : W) (A : Machine 1) (L : ℕ)
    (O : Fin 1 × W → StateT σ PMF W) (size : ∀ q u, ∀ z ∈ (O (0,code k q) u).support,z.1.length ≤ L)
    (x : W) (s : σ) :
    let P := program A.time k
    (reduction P A A.time L).cost ≤ factor P A.time A.time L * A.cost ∧
    (reduction P A A.time L).runWith O x s =
      (A.runWith (joined O (code k)) x ((),s)).map fun z => (z.1,z.2.2) := by
  exact ⟨cost_le _ _ _ _ (flags ..).1 (flags ..).2,machine_law O _ _ A A.time L (flags ..).1
    (flags ..).2 (clean_law A.time k) (fun q hq => by simpa [code] using hq) size x s⟩

end Foundations.FinalBlockMaskTape
