import Definitions.Def_Foundations_GrayChecksumGame

/-! Aligned-message single-key PMAC in the parameter range where the final
inverse-field coefficient is distinct from all occupied prefix coefficients.
All initialized, inner and final calls target the same base function. -/
namespace Foundations.GrayAlignedMode
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion GrayChecksumGame GrayParallelMAC
def index {n L : ℕ} (h : L<2^n) (i : Fin L) : Fin (2^n) := ⟨i.val+1,by omega⟩
def place {n L : ℕ} (h : L<2^n) (last : Fin (2^n)) : Option (Port n L) → Fin (2^n) × Block n
  | none => (0,0)
  | some (.inl z) => (index h z.1,z.2)
  | some (.inr x) => (last,x)
def code {n L : ℕ} (last : Fin (2^n)) (hl : L<last.val) : Option (Port n L) ↪ Fin (2^n) × Block n where
  toFun := place (hl.trans last.isLt) last
  inj' := by
    rintro (_ | (x | x)) (_ | (y | y)) eq
    all_goals try rfl
    all_goals simp only [place,Prod.mk.injEq] at eq
    all_goals try have hi := congrArg Fin.val eq.1
    all_goals try simp only [index,Fin.val_zero] at *
    all_goals first | omega | exact congrArg (fun u => some (Sum.inr u)) eq.2 |
      exact congrArg (fun u => some (Sum.inl u)) (Prod.ext (Fin.ext (by omega)) eq.2)
noncomputable def aligned {n L : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K)
    (g : Block n → Block n) (m : Message n L) :=
  let s := g 0
  g (digest (fun z => g (z.2+scale e (e (gray n (z.1.val+1))) s)) m + scale e X⁻¹ s)
theorem security {n L : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K)
    (last : Fin (2^n)) (hl : L<last.val) (mask : e (gray n last.val)=X⁻¹)
    (a : Tree (Message n L) (Block n)) (Q : ℕ) (cap : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Message n L → Block n)
    |prob U (fun g => (transcript (aligned e X g) a).1=true)-
      prob V (fun f => (transcript f a).1=true)| ≤
      ((((L+1)*Q+1).choose 2 : ℝ)+(Q.choose 2:ℝ))/2^n := by
  intro U V
  let c := code last hl
  let addr := fun s z => GrayAddressCollision.address e s (c (some z))
  have app (q : Option (Port n L)) : c q = place (hl.trans last.isLt) last q := rfl
  have seed (s : Block n) : GrayAddressCollision.address e s (c none)=0 := by
    have g0 : gray n 0=0 := by funext b;simp [gray];rfl
    simp [GrayAddressCollision.address,app,place,g0,scale]
  have sw := GraySeedSwitch.switching e c seed (expand a) ((L+1)*Q) (fun f =>
    (trace f a).2.trans (Nat.mul_le_mul_left _ (cap _)))
  have eq (g : Block n → Block n) : GrayChecksumGame.tag (g ∘ addr (g 0))=aligned e X g := by
    funext m
    simp [GrayChecksumGame.tag,addr,GrayAddressCollision.address,app,place,aligned,index,mask,Function.comp_def]
  have out (g : Block n → Block n) :
      (transcript (g ∘ addr (g 0)) (expand a)).1=(transcript (aligned e X g) a).1 := by
    rw [(trace _ a).1,eq]
  change |prob U (fun g => (transcript (g ∘ addr (g 0)) (expand a)).1=true)-_|≤_ at sw
  simp_rw [out] at sw
  have other := GrayChecksumGame.uniform a Q cap
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add sw other)

def query {n L : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (s : Block n) : Port n L → Block n
  | .inl z => z.2+scale e (e (gray n (z.1.val+1))) s
  | .inr h => h+scale e X⁻¹ s
noncomputable def test {n L : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (a : Tree (Message n L) (Block n)) :
    Tree (Block n) (Block n) := .liftBind 0 fun s => forward (query e X s) (expand a)
theorem calls {n L : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (a : Tree (Message n L) (Block n))
    (g : Block n → Block n) :
    (transcript g (test e X a)).1=(transcript (aligned e X g) a).1 ∧
    (transcript g (test e X a)).2.length≤(L+1)*(transcript (aligned e X g) a).2.length+1 := by
  let s := g 0
  have eq : GrayChecksumGame.tag (g ∘ query (L:=L) e X s)=aligned e X g := rfl
  have h := trace (g ∘ query e X s) a
  change (transcript g (forward (query e X s) (expand a))).1=_ ∧
    (0::(transcript g (forward (query e X s) (expand a))).2).length≤_
  rw [forward_trace]
  simp only [eq] at h
  exact ⟨h.1,by simpa using Nat.succ_le_succ h.2⟩
theorem reduction {n L : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K)
    (last : Fin (2^n)) (hl : L<last.val) (mask : e (gray n last.val)=X⁻¹)
    (F : PMF (Block n → Block n)) (a : Tree (Message n L) (Block n)) (Q : ℕ)
    (cap : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Message n L → Block n)
    let win := fun (D : PMF (Block n → Block n)) => prob D (fun g => (transcript g (test e X a)).1=true)
    (∀ g,(transcript g (test e X a)).2.length≤(L+1)*Q+1) ∧
    |prob F (fun g => (transcript (aligned e X g) a).1=true)-prob V (fun f => (transcript f a).1=true)| ≤
      |win F-win U|+((((L+1)*Q+1).choose 2 : ℝ)+(Q.choose 2:ℝ))/2^n := by
  intro U V win
  have eq (D : PMF (Block n → Block n)) : win D=prob D (fun g => (transcript (aligned e X g) a).1=true) := by
    simp only [win,(calls e X a _).1]
  refine ⟨fun g => (calls e X a g).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (cap _)) _),?_⟩
  rw [eq F,eq U]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (security e X last hl mask a Q cap))
end Foundations.GrayAlignedMode
