import Definitions.Def_Foundations_CBCFreshSchedule
import Definitions.Def_Foundations_Signature

/-! # CBC as a multi-query computational UHF (CBC part of Corollary 7.5)
The block-function reduction makes at most Q(L+1) adaptive calls. -/
namespace Foundations.CBCFreshCollision
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule

def scan {M Y : Type} [DecidableEq Y] : List M → List Y → Tree M Y
  | [],s => .pure (decide (¬s.Nodup))
  | x::xs,s => .liftBind x fun y => scan xs (y::s)

theorem scan_run {M Y : Type} [DecidableEq Y] (g : M → Y) (xs : List M) (s : List Y) :
    transcript g (scan xs s) = (decide (¬((xs.map g).reverse ++ s).Nodup),xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change ((transcript g (scan xs (g x::s))).1,x::(transcript g (scan xs (g x::s))).2) = _
    rw [ih];simp

noncomputable def probe {n L Q : ℕ} (m : Fin Q ↪ Input n L) :=
  scan (Y:=Block n) (List.ofFn (extend (suffix m) ∘ m)) []

theorem trace {n L Q : ℕ} (m : Fin Q ↪ Input n L) (g : CBCInput n (L+1) → Block n) :
    transcript g (probe m) = (decide (¬Function.Injective (g ∘ extend (suffix m) ∘ m)),
      List.ofFn (extend (suffix m) ∘ m)) := by
  simp [probe,scan_run,List.map_ofFn,List.nodup_ofFn,Function.comp_assoc]

def tag {n L : ℕ} (g : Block n → Block n) (x : Input n L) := cbcMacBlocks g 0 (blocks x)

noncomputable def baseWin {n L Q : ℕ} (m : Fin Q ↪ Input n L) (F : PMF (Block n → Block n)) :=
  prob (experiment (PMF.pure (expand (probe m))) F) (·=true)

theorem bound {n L Q : ℕ} (m : Fin Q ↪ Input n L) (space : L*Q < 2^n) (F : PMF (Block n → Block n)) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    (∀ g, (transcript g (expand (probe m))).2.length ≤ (L+1)*Q) ∧
    prob F (fun g => ¬ Function.Injective (tag g ∘ m)) ≤ |baseWin m F - baseWin m U| +
      (Q:ℝ)^2 * ((L+1:ℕ):ℝ)^2 / 2^n + (Q.choose 2 : ℝ)/2^n := by
  classical
  let D := PMF.pure (probe m)
  have adm : ∀ a, D a ≠ 0 → CBCAdmissible Q a := by
    intro a ha; have := (PMF.mem_support_pure_iff ..).mp ((PMF.mem_support_iff ..).mpr ha)
    subst a; intro g
    change CBCPrefixFree (transcript g (probe m)).2 ∧ (transcript g (probe m)).2.length ≤ Q
    rw [trace];exact ⟨prefix_free m space,by simp⟩
  have h := prefix_bound n (L+1) Q D adm F
  refine ⟨h.1 _ (by simp [D]),?_⟩
  have real : acceptance D F = prob F (fun g => ¬ Function.Injective (cbcMacFinite g ∘ extend (suffix m) ∘ m)) := by
    unfold acceptance experiment D
    rw [PMF.bind_map]
    simp only [Function.comp_apply,PMF.pure_map,trace]
    change prob (F.map (fun g => decide (¬Function.Injective (cbcMacFinite g ∘ extend (suffix m) ∘ m)))) (·=true) = _
    unfold prob;rw [PMF.toOuterMeasure_map_apply];simp only [Set.preimage,Set.mem_ofPred_eq,decide_eq_true_eq]
  have inc : prob F (fun g => ¬Function.Injective (tag g ∘ m)) ≤ acceptance D F := by
    rw [real];apply Signature.prob_mono
    intro g no hi;apply no
    intro i j eq;apply hi
    simpa [Function.comp_apply,cbcMacFinite,blocks_extend,tag] using
      congrArg (fun b => g (b + suffix m)) eq
  let j : Fin Q ↪ CBCInput n (L+1) := ⟨extend (suffix m) ∘ m,by
    intro i j he;apply m.injective;apply inj
    apply List.append_cancel_right (bs:= [suffix m])
    simpa [blocks_extend] using congrArg cbcInputBlocks he⟩
  let V := Probability.PMF.uniformOfFintype (CBCInput n (L+1) → Block n)
  have ideal : cbcIdealSuccess n (L+1) D ≤ (Q.choose 2 : ℝ)/2^n := by
    have hl : V.map (fun g => g ∘ j) = Probability.PMF.uniformOfFintype (Fin Q → Block n) :=
      Probability.PMF.uniformOfFintype_pi_map_comp_embedding j
    have hb := CommonSuffixTest.ideal (Q:=Q) (Y:=Block n)
    rw [←hl] at hb
    have eq : cbcIdealSuccess n (L+1) D = prob V (fun g => ¬ Function.Injective (g ∘ j)) := by
      unfold cbcIdealSuccess
      change ((V.bind fun f => D.bind fun a => PMF.pure (transcript f a).1) true).toReal = _
      simp only [D,PMF.pure_bind,trace,PMF.bind_pure_comp]
      rw [←CarterWegman.prob_true]
      rw [show (V.bind fun f => PMF.pure (decide (¬Function.Injective (f ∘ extend (suffix m) ∘ m)))) = V.map (fun f => decide (¬Function.Injective (f ∘ extend (suffix m) ∘ m))) from PMF.bind_pure_comp ..]
      change prob (V.map (fun f => decide (¬Function.Injective (f ∘ extend (suffix m) ∘ m)))) (·=true) = _
      unfold prob;rw [PMF.toOuterMeasure_map_apply];simp only [Set.preimage,Set.mem_ofPred_eq,decide_eq_true_eq]; rfl
    rw [eq]
    unfold prob at hb ⊢
    rw [PMF.toOuterMeasure_map_apply] at hb
    simpa [Set.preimage,BitString.card] using hb
  have gap := h.2
  simp only [D,PMF.pure_map] at gap
  change |acceptance D F - cbcIdealSuccess n (L+1) D| ≤ |baseWin m F - baseWin m _| + _ at gap
  linarith [le_abs_self (acceptance D F - cbcIdealSuccess n (L+1) D)]

end Foundations.CBCFreshCollision
