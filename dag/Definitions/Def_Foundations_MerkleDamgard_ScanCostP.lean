import Definitions.Def_Foundations_MerkleDamgard_QProgs

/-! # Uniform clock for the Merkle–Damgård backward comparison
In each nonterminal round only two bounded moves and three primitives can
lengthen a tape. Framing the two unequal blocks terminates the scan. Charging
this quadratic output cost once gives polynomial coefficients in width and fuel.
-/
namespace Foundations.MerkleDamgard.MDP
open SigabaNeo SigabaNeo.Tape Cslib Turing MDL MDQ

private theorem branchBlank {p q : XProg 17} (i : Fin 17) {M T U : ℕ}
    (h : Kit.XUBP p M T U) (g : Kit.XUBP q M T U) :
    Kit.XUBP (.ifBlank i p q) M (T+1) U := by
  intro l hl
  exact ⟨Nat.add_le_add_right (max_le (h l hl).1 (g l hl).1) 1,
    fun t => max_le ((h l hl).2 t) ((g l hl).2 t)⟩

private theorem branchBit {p q : XProg 17} (i : Fin 17) {M T U : ℕ}
    (h : Kit.XUBP p M T U) (g : Kit.XUBP q M T U) :
    Kit.XUBP (.ifBit i p q) M (T+1) U := by
  intro l hl
  exact ⟨Nat.add_le_add_right (max_le (h l hl).1 (g l hl).1) 1,
    fun t => max_le ((h l hl).2 t) ((g l hl).2 t)⟩

private theorem count_move (a b : Fin 17) (m : ℕ) : (moveT a b m).pcount = 2*m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [moveT,Prog.pcount,ih]; omega

private theorem stepBound {p : Prog 17} (hp : p.LoopFree) {M d U : ℕ}
    (hc : p.pcount ≤ d) (hu : M+d ≤ U) :
    Kit.XUBP (.prog p) M (d*(2*U+5)) (M+d) := by
  intro l hl
  refine ⟨(Prog.timeBoundT_le_pcount p hp l hl).trans (Nat.mul_le_mul hc (by omega)),
    fun t => (Prog.lenBoundT_le_pcount p hp l hl t).trans (by omega)⟩

/-- Fixed overall tape budget U throughout the descent, before emitting the result. -/
theorem scan_budget {A B : ℕ} (hout : P2 outXY A B) (m f M U : ℕ)
    (hu : M+(f+1)*(5*(2*m+1)) ≤ U) :
    Kit.XUBP (scanCh m f) M
      ((f+1)*(5*((2*m+1)*(2*U+5))+3)+A*(U+1)^2) ((B+1)*(U+1)) := by
  let d := 2*m+1
  let t := d*(2*U+5)
  let V := (B+1)*(U+1)
  have hd : 1 ≤ d := by dsimp [d]; omega
  change M+(f+1)*(5*d) ≤ U at hu
  change Kit.XUBP _ M ((f+1)*(5*t+3)+A*(U+1)^2) V
  have hV : U ≤ V := by dsimp [V]; nlinarith
  have step (p : Prog 17) (hp : p.LoopFree) (hc : p.pcount ≤ d)
      (x : ℕ) (hx : x+d ≤ U) : Kit.XUBP (.prog p) x t (x+d) := stepBound hp hc hx
  have skip (x : ℕ) (hx : x+d ≤ U) : Kit.XUBP skipX x t V :=
    (step (.prim (.copy 0 0)) trivial hd x hx).mono le_rfl (by omega)
  induction f generalizing M with
  | zero =>
    simp only [Nat.zero_add,one_mul] at hu ⊢
    exact (skip M (by omega)).mono (by omega) le_rfl
  | succ f ih =>
    rw [scanCh]
    rw [Nat.succ_add, Nat.succ_mul] at hu
    have h5 : M+5*d ≤ U := by omega
    let R := (f+1)*(5*t+3)+A*(U+1)^2
    have hrec : Kit.XUBP (scanCh m f) (M+d+d+d+d+d) R V := ih _ (by omega)
    have s1 := step (moveT 4 10 m) (loopFree_moveT ..) (by rw [count_move]) M (by omega)
    have s2 := step (moveT 3 11 m) (loopFree_moveT ..) (by rw [count_move]) (M+d) (by omega)
    have s3 := step (.prim (.eq 10 11 5)) trivial hd (M+d+d) (by omega)
    have s4 := step (.prim (.clear 10)) trivial hd (M+d+d+d) (by omega)
    have s5 := step (.prim (.clear 11)) trivial hd (M+d+d+d+d) (by omega)
    have hout' : Kit.XUBP outXY (M+d+d+d) (t+(t+R)) V := by
      apply (hout _).mono
      · have e : (M+d+d+d+1)^2 ≤ (U+1)^2 := Nat.pow_le_pow_left (by omega) 2
        have := Nat.mul_le_mul_left A e
        dsimp [R]; omega
      · dsimp [V]; gcongr <;> omega
    have hbit := branchBit 5 (s4.seq (s5.seq hrec)) hout'
    have hbody := s1.seq (s2.seq (s3.seq hbit))
    have hskip := skip M (by omega)
    have hinner := branchBlank 3 (hskip.mono (by omega) le_rfl) hbody
    apply (branchBlank 4 (hskip.mono (by omega) le_rfl) hinner).mono _ le_rfl
    dsimp only [R]; nlinarith

/-- Absolute coefficients for every scan, with polynomial dependence on m and f. -/
theorem scan_uniform : ∃ K : ℕ, ∀ m f,
    P2 (scanCh m f) (K*(m+f+1)^5) (K*(m+f+1)^2) := by
  obtain ⟨a,b,h⟩ := p2_appFr
  let A := a+a*(b+1)^2
  let B := b*(b+1)
  have hout : P2 outXY A B := (h 9 10 (by decide)).seq (h 9 11 (by decide))
  refine ⟨2000*(A+B+1),fun m f M => ?_⟩
  let z := m+f+1
  let u := M+(f+1)*(5*(2*m+1))
  have hz : 1 ≤ z := by dsimp [z]; omega
  have hf : f+1 ≤ z := by dsimp [z]; omega
  have hm : 2*m+1 ≤ 2*z := by dsimp [z]; omega
  have hc : (f+1)*(5*(2*m+1)) ≤ 10*z^2 := by
    calc _ ≤ z*(5*(2*z)) := Nat.mul_le_mul hf (Nat.mul_le_mul_left _ hm)
         _ = _ := by ring
  have hu : u+1 ≤ 11*z^2*(M+1) := by dsimp [u]; nlinarith [Nat.one_le_pow 2 z hz]
  have hu' : 2*u+5 ≤ 25*z^2*(M+1) := by nlinarith [Nat.one_le_pow 2 z hz]
  have hu2 := Nat.pow_le_pow_left hu 2
  have hc2 := Nat.mul_le_mul hm hu'
  have hc3 := Nat.mul_le_mul hf (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hc2) 3)
  have hB := Nat.mul_le_mul_left (B+1) hu
  have hA := Nat.mul_le_mul_left A hu2
  apply (scan_budget hout m f M u le_rfl).mono
  · change _ ≤ 2000*(A+B+1)*z^5*(M+1)^2
    calc _ ≤ z*(5*((2*z)*(25*z^2*(M+1)))+3)+A*(11*z^2*(M+1))^2 := Nat.add_le_add hc3 hA
         _ ≤ _ := by
           obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hz
           rw [hr]; ring_nf; omega
  · change _ ≤ 2000*(A+B+1)*z^2*(M+1)
    exact hB.trans (by nlinarith)

/-- The eight unframing instructions add a fixed factor to the scan clock. -/
theorem scProg_uniform : ∃ K : ℕ, ∀ m f,
    P2 (scProg m f) (K*(m+f+1)^5) (K*(m+f+1)^2) := by
  obtain ⟨K,h⟩ := scan_uniform
  refine ⟨500000000*(K+1),fun m f => ?_⟩
  have hU := p2_unfrX
  have hP := (hU 0 1 (by decide)).seq ((hU 0 1 (by decide)).seq ((hU 0 1 (by decide)).seq
    ((hU 0 1 (by decide)).seq ((hU 0 1 (by decide)).seq ((hU 0 1 (by decide)).seq
    ((hU 0 3 (by decide)).seq ((hU 0 4 (by decide)).seq (h m f))))))))
  apply hP.mono <;> ring_nf <;> omega

end Foundations.MerkleDamgard.MDP
