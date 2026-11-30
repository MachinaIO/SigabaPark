import Definitions.Def_Foundations_HashExtensionProbe
import Definitions.Def_Foundations_RejectionBudget

namespace Foundations.HashExtensionProbe
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open EncodedPRFForward (W)

noncomputable def base : ℕ := QFetch.fetchC 1 0 0 * (QFetch.fetchC 0 0 1 *
  ((GGMHM.KM + 6 * 3^42 * 65 * 241) * 4^2))

theorem driver_cost : driver.cost ≤ base := by
  have e : echo.cost ≤ (GGMHM.KM + 6 * 3^42 * 65 * 241)*4^2 :=
    GlueP.cost_boundedM_le (.prim (.copy 41 0)) trivial 1
  exact (QFetch.cost_fetchM_le ..).trans (Nat.mul_le_mul_left _
    ((QFetch.cost_fetchM_le ..).trans (Nat.mul_le_mul_left _ e)))

def budgetFor (d B n : ℕ) : ℕ :=
  let C := 2*B+n+10
  let Z := 240*C+50
  let T := 2*RejectionForward.work C (d+2*B+n+2) + queryTime B n
  (24*(360*3^9*(Z+4)*(50+Z)+(T+32))+1)*6*d

noncomputable abbrev budget := budgetFor base

theorem estimate_core (A : Machine 2) (d : ℕ) (hd₀ : A.cost ≤ d) (a b : W) (n B : ℕ) (ha : a.length ≤ B) (hb : b.length ≤ B) :
    (InlineFwd.fwdMachine (handlersOf A.time a b n) A [] (limitOf A.time a b n) 1).cost ≤ budgetFor d B n := by
  let C := 2*B+n+10
  let Z := 240*C+50
  let T := 2*RejectionForward.work C (d+2*B+n+2) + queryTime B n
  let H := handlersOf A.time a b n
  have ht₀ := (Nat.le_add_right A.time A.descLen).trans hd₀
  have counts (x : W) (hx : x.length ≤ B) (f : Bool) :
      pcount (pre x n) ≤ C ∧ pcount (post f) ≤ C := by
    cases f <;> simp [C,pre,post,DHM.pcount_emitW,pcount,MultiTapeTM.length_frame] <;> omega
  have bounds (x : W) (hx : x.length ≤ B) (f : Bool) :
      clock A.time x n f ≤ T ∧ Fintype.card (routine A.time x n f).State ≤ 120*C+12 := by
    obtain ⟨h₁,h₂⟩ := counts x hx f
    have hp : (pre x n).LoopFree := DHM.lf_emitW ..
    have hq : (post f).LoopFree := by cases f <;> exact ⟨trivial,trivial,trivial⟩
    have tb (P : Prog 6) (h : P.LoopFree) (hc : pcount P ≤ C) :
        P.timeBoundT (fun _ => cap A.time x n) ≤ RejectionForward.work C (d+2*B+n+2) := by
      apply (timeBoundT_le_pcount P h _ (fun _ => le_refl _)).trans
      exact Nat.mul_le_mul hc (by unfold cap; omega)
    constructor
    · have h1 := tb _ hp h₁
      have h2 := tb _ hq h₂
      have qt : queryTime x.length n ≤ queryTime B n := by unfold queryTime; omega
      unfold clock T; omega
    · change Fintype.card (seqQ (ops' := 1) (.prog (pre x n)) 0 RejectionForward.ports (.prog (post f)) _).State ≤ _
      rw [states_seqQ]
      change (pre x n).size+12+(post f).size ≤ _
      have := DHM.size_le_of_loopFree hp
      have := DHM.size_le_of_loopFree hq
      omega
  have hq : limitOf A.time a b n ≤ T := max_le (bounds a ha true).1 (bounds b hb false).1
  let z := 1+∑ o, (9+(InlineFwd.H₀ H o).states)
  have hz : z ≤ Z := by
    have hs (o : Fin 2) : (InlineFwd.H₀ H o).states = Fintype.card (H o).State+1 :=
      Fintype.card_option
    simp only [z,Fin.sum_univ_two,hs]
    have h0 : Fintype.card (H 0).State ≤ 120*C+12 := (bounds b hb false).2
    have h1 : Fintype.card (H 1).State ≤ 120*C+12 := (bounds a ha true).2
    unfold Z; omega
  have sz : Nat.size z ≤ Z := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hz
  have hd : linDescFactor (InlineFwd.H₀ H) ≤ 360*3^9*(Z+4)*(50+Z) := by
    change 360*3^9*(z+4)*(50+Nat.size z) ≤ _
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  apply (InlineFwd.cost_fwdMachine_le H A [] (limitOf A.time a b n) 1).trans
  apply Nat.mul_le_mul _ hd₀
  change (InlineFwd.chanFactor 1*(linDescFactor (InlineFwd.H₀ H)+(limitOf A.time a b n+2*1+4*2+22))+1)*
    InlineFwd.wsFactor 0 ≤ (24*(360*3^9*(Z+4)*(50+Z)+(T+32))+1)*6
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul
    (by decide : InlineFwd.chanFactor 1 ≤ 24) (by omega)) 1) (by decide)

theorem estimate (a b : W) (n B : ℕ) (ha : a.length ≤ B) (hb : b.length ≤ B) :
    (machine a b n).cost ≤ budget B n := estimate_core driver base driver_cost a b n B ha hb

end Foundations.HashExtensionProbe
