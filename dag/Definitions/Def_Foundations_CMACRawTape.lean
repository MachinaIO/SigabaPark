import Definitions.Def_Foundations_EncodedPRFPadForward
import Definitions.Def_Foundations_FinalBlockMaskTape

/-! # Six-tape CMAC final-block encoder
The length scan distinguishes positive block multiples from short final blocks,
including the empty input. Only the second branch adds a 10-star suffix. -/
namespace Foundations.CMACRawTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib EncodedPRFForward

def full (n i : ℕ) : Bool := decide (i ≠ 0 ∧ i % n = 0)
def code (n : ℕ) (k : Bool → W) (q : W) : W :=
  if full n q.length then FinalBlockMaskTape.code (k true) q
  else FinalBlockMaskTape.code (k false) (EncodedPRF.pad n q)

def maskOut (B : ℕ) (k : W) : Prog 6 :=
  CWA.revN 4 5 B ⨾ putW 3 k.reverse ⨾ .prim (.carry OTP.xorOp 4 3) ⨾
    .prim (.clear 3) ⨾ CWA.revN 5 4 B

theorem mask_flags (B : ℕ) (k : W) : (maskOut B k).LoopFree ∧ (maskOut B k).CoinFree := by
  refine ⟨⟨CWA.lf_revN ..,loopFree_putW ..,trivial,trivial,CWA.lf_revN ..⟩,?_⟩
  have h := CWA.cf_revN (4:Fin 6) 5 B
  have h' := CWA.cf_revN (5:Fin 6) 4 B
  have h'' := coinFree_putW (3:Fin 6) k.reverse
  simp only [Prog.CoinFree] at *
  simp [maskOut,Prog.coinFreeB, *]

theorem mask_law (B : ℕ) (k q w : W) (hw : w.length ≤ B) :
    (maskOut B k).run (Function.update (initial q) 5 w) =
      Function.update (initial q) 5 (FinalBlockMaskTape.code k w) := by
  have hx : (OTP.xorWord w.reverse k.reverse).length ≤ B := by simpa using hw
  have fold (a b : W) : (carryOp OTP.xorOp a b).2 = OTP.xorWord a b := rfl
  simp only [maskOut,run_seq,run_prim,Prim.apply,CWA.run_revN (by decide : (4:Fin 6) ≠ 5),
    CWA.run_revN (by decide : (5:Fin 6) ≠ 4),run_putW]
  funext j
  fin_cases j <;> simp [Inline.layout,Function.update_apply,FinalBlockMaskTape.code,
    List.take_of_length_le hw,List.drop_eq_nil_of_le hw,fold,List.take_of_length_le hx,List.drop_eq_nil_of_le hx]

def branch (n T : ℕ) (k : Bool → W) (i : ℕ) : Prog 6 :=
  if full n i then FinalBlockMaskTape.program T (k true)
  else EncodedPRFPadForward.encoder n T ⨾ maskOut (T+n) (k false)

def scan (b : ℕ → Prog 6) : ℕ → ℕ → Prog 6
  | i,0 => b i
  | i,f+1 => .ifBlank 3 (b i) (.prim (.tail 3) ⨾ scan b (i+1) f)

def program (n T : ℕ) (k : Bool → W) : Prog 6 := .prim (.copy 3 0) ⨾ scan (branch n T k) 0 T

theorem scan_law (b : ℕ → Prog 6) (i f : ℕ) (q x : W) (hx : x.length ≤ f) :
    (scan b i f).run (Function.update (initial q) 3 x) = (b (i+x.length)).run (initial q) := by
  have empty : Function.update (initial q) 3 [] = initial q := by
    funext j; fin_cases j <;> simp [Inline.layout]
  induction f generalizing i x with
  | zero => obtain rfl : x=[] := List.length_eq_zero_iff.mp (by omega); simp [scan,empty]
  | succ f ih =>
    rw [scan,run_ifBlank]
    cases x with
    | nil => simp [Inline.layout,empty]
    | cons a x =>
      simp only [Function.update_self,List.cons_ne_nil,↓reduceIte,run_seq,run_prim]
      have step : (Prim.tail 3).apply (Function.update (initial q) 3 (a::x)) =
          Function.update (initial q) 3 x := by funext j;fin_cases j <;> simp [Prim.apply]
      rw [step,ih (i+1) x (by simpa using hx)]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem clean_law (n T : ℕ) (hn : 0<n) (k : Bool → W) : clean (program n T k) (code n k) T := by
  intro q hq
  rw [program,run_seq,run_prim]
  change (scan _ 0 T).run (Function.update (initial q) 3 q) = _
  rw [scan_law _ _ _ _ _ hq,Nat.zero_add]
  unfold branch code
  split
  · exact FinalBlockMaskTape.clean_law T (k true) q hq
  · rw [run_seq,EncodedPRFPadForward.clean_pad n T hn q hq,mask_law _ _ _ _ (EncodedPRFPadForward.length_le n T hn q hq)]

theorem flags (n T : ℕ) (k : Bool → W) :
    (program n T k).LoopFree ∧ (program n T k).CoinFree := by
  have hb (i : ℕ) : (branch n T k i).LoopFree ∧ (branch n T k i).CoinFree := by
    unfold branch
    split
    · exact FinalBlockMaskTape.flags ..
    · have z := EncodedPRFPadForward.enc_shape n T
      have t := mask_flags (T+n) (k false)
      exact ⟨⟨z.1,t.1⟩,by simpa only [Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true] using And.intro z.2 t.2⟩
  have hs (i f : ℕ) : (scan (branch n T k) i f).LoopFree ∧ (scan (branch n T k) i f).CoinFree := by
    induction f generalizing i with
    | zero => exact hb i
    | succ f ih =>
      refine ⟨⟨(hb i).1,trivial,(ih (i+1)).1⟩,?_⟩
      simpa only [scan,Prog.CoinFree,Prog.coinFreeB,Bool.true_and,Bool.and_eq_true] using
        And.intro (hb i).2 (ih (i+1)).2
  exact ⟨⟨trivial,(hs 0 T).1⟩,by simpa only [program,Prog.CoinFree,Prog.coinFreeB,Bool.true_and] using (hs 0 T).2⟩

theorem forwarding {σ : Type} (n : ℕ) (hn : 0<n) (k : Bool → W) (A : Machine 1) (L : ℕ)
    (O : Fin 1 × W → StateT σ PMF W) (size : ∀ q u, ∀ z ∈ (O (0,code n k q) u).support,z.1.length ≤ L)
    (x : W) (s : σ) :
    let P := program n A.time k
    (reduction P A (A.time+n) L).cost ≤ factor P A.time (A.time+n) L * A.cost ∧
    (reduction P A (A.time+n) L).runWith O x s =
      (A.runWith (joined O (code n k)) x ((),s)).map fun z => (z.1,z.2.2) := by
  refine ⟨cost_le _ _ _ _ (flags ..).1 (flags ..).2,machine_law O _ _ A _ L (flags ..).1
    (flags ..).2 (clean_law n A.time hn k) ?_ size x s⟩
  intro q hq
  unfold code
  split
  · simp [FinalBlockMaskTape.code]; omega
  · simpa [FinalBlockMaskTape.code] using EncodedPRFPadForward.length_le n A.time hn q hq

end Foundations.CMACRawTape
