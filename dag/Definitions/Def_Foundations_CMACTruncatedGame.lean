import Definitions.Def_Foundations_CMACSeedIndependent
import Definitions.Def_Foundations_TruncatedCBC

/-! # Truncated single-key CMAC on arbitrary bounded bit strings
Boneh–Shoup §§6.7 and 6.10, pp. 236–242. The ideal block-function
comparison applies even when the adversary sees only a prefix of each tag.
The block-oracle test shares its mask seed across all requests. -/
namespace Foundations.CMACTruncatedGame
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open TruncatedCBC (first truncate)
def convert {M : Type} {w : ℕ} : Tree M (Block w) → Tree M W
  | .pure b => .pure b
  | .liftBind q k => .liftBind q fun y => convert (k (PRF.wordFun w y))
theorem converted {M : Type} {w : ℕ} (a : Tree M (Block w)) (f : M → W) :
    transcript f (convert a)=transcript (PRF.wordFun w ∘ f) a := by
  induction a with
  | pure => rfl
  | liftBind q k ih => change ((transcript f (convert (k _))).1,q::(transcript f (convert (k _))).2)=_;rw [ih];rfl
def tag {n T : ℕ} (hn : 0<n) (r : W) (w : ℕ) (g : Block n → Block n) (q : Relay.WordLe T) :=
  PRF.wordFun w (CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val w)
def test {n T w : ℕ} (hn : 0<n) (r : W) (a : Tree (Relay.WordLe T) (Block w)) :=
  CMACGeneralReduction.reduction hn r w (convert a)
theorem execution {n T w : ℕ} (hn : 0<n) (r : W) (a : Tree (Relay.WordLe T) (Block w)) (g : Block n → Block n) :
    (transcript g (test hn r a)).1=(transcript (tag hn r w g) a).1 ∧
    (transcript g (test hn r a)).2.length≤1+(T/n+1)*(transcript (tag hn r w g) a).2.length := by
  unfold tag test
  simpa only [converted,Function.comp_def] using CMACGeneralReduction.law hn r w (convert a) g
theorem cuts {n T w : ℕ} (hn : 0<n) (hw : w≤n) (r : W) (g : Block n → Block n) :
    tag (T:=T) hn r w g = first hw ∘ tag hn r n g := by
  funext q i
  simp [tag,CMACGeneralReduction.implemented,CMACGeneralReduction.rawTag,first,PRF.wordFun,
    List.getD_eq_getElem?_getD,List.getElem?_take,i.isLt,Nat.lt_of_lt_of_le i.isLt hw]
noncomputable def win {M Y : Type} (D : PMF (M → Y)) (a : Tree M Y) :=
  prob D (fun f => (transcript f a).1=true)
theorem smooth {n T w : ℕ} (hn : 0<n) (hw : w≤n) (r : W) (hr : r.length+1=n)
    (a : Tree (Relay.WordLe T) (Block w)) (Q : ℕ) (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block w)
    |win U (test hn (r++[true]) a)-win R a| ≤
      ((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n) + 12*((Q+1).choose 2:ℝ)/2^n := by
  let m := r++[true]
  have h := CMACSeedIndependent.smoothing hn r hr (truncate hw a) Q (fun f => by
    rw [TruncatedCBC.trace];exact limit _)
  dsimp only at h ⊢
  change |prob _ (fun g => (transcript (tag hn m n g) (truncate hw a)).1=true)-_|≤_ at h
  rw [← TruncatedCBC.uniform hw (Function.Embedding.refl (Relay.WordLe T))]
  unfold win prob at *
  rw [PMF.toOuterMeasure_map_apply]
  simpa only [execution,TruncatedCBC.trace,cuts hn hw,Set.preimage,Set.mem_ofPred_eq,
    Function.comp_def,Function.Embedding.refl_apply,m] using h

end Foundations.CMACTruncatedGame
