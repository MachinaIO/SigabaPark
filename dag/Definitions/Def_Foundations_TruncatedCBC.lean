import Definitions.Def_Foundations_EncryptedCBCGame
import Definitions.Def_Foundations_HashIndexedXor

/-! # Injective padding and tag truncation for ECBC (ANSI CBC-MAC)
A truncated interface can be simulated by taking the first w bits of each
full response. Its ideal random function remains exactly uniform. -/
namespace Foundations.TruncatedCBC
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision HashComposeTrace

def first {w n : ℕ} (h : w ≤ n) (x : Block n) : Block w := fun i => x (Fin.castLE h i)

def truncate {M : Type} {w n : ℕ} (h : w ≤ n) : Tree M (Block w) → Tree M (Block n)
  | .pure b => .pure b
  | .liftBind x c => .liftBind x fun y => truncate h (c (first h y))

theorem trace {M : Type} {w n : ℕ} (h : w ≤ n) (f : M → Block n) (a : Tree M (Block w)) :
    transcript f (truncate h a) = transcript (first h ∘ f) a := by
  induction a with
  | pure => rfl
  | liftBind x c ih =>
    change ((transcript f (truncate h (c (first h (f x))))).1,x::(transcript f (truncate h (c (first h (f x))))).2) = _
    rw [ih];rfl

theorem uniform {M X : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    {w n : ℕ} (h : w ≤ n) (e : M ↪ X) :
    (Probability.PMF.uniformOfFintype (X → Block n)).map (fun f => first h ∘ f ∘ e) =
      Probability.PMF.uniformOfFintype (M → Block w) := by
  let cut : (M → Block n) →+ (M → Block w) :=
    { toFun := fun g => first h ∘ g, map_zero' := rfl, map_add' := fun a b => rfl }
  have sur : Function.Surjective cut := by
    intro g
    refine ⟨fun m i => if hi : i.val < w then g m ⟨i.val,hi⟩ else false,?_⟩
    funext m i
    change (if hi : i.val < w then g m ⟨i.val,hi⟩ else false) = g m i
    rw [dif_pos i.isLt]
  have ha := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α:=Block n) e
  have hb := Probability.PMF.uniformOfFintype_map_addHom cut sur
  rw [←ha,PMF.map_comp] at hb
  exact hb

theorem security {M : Type} [Fintype M] [DecidableEq M] {n L Q w : ℕ}
    (width : w ≤ n) (pad : M ↪ Input n L) (F G : PMF (Block n → Block n))
    (space : L*Q < 2^n) (δ : ℝ) (hn : 0 ≤ δ)
    (inner : ∀ a : Tree (Block n) (Block n), (∀ g, (transcript g a).2.length ≤ (L+1)*Q) →
      |prob (experiment (PMF.pure a) F) (·=true) - prob (experiment (PMF.pure a)
        (Probability.PMF.uniformOfFintype (Block n → Block n))) (·=true)| ≤ δ)
    (a : Tree M (Block w)) (limit : ∀ f, (transcript f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (M → Block w)
    let win := fun (D : PMF (Block n → Block n)) => prob (F.bind fun g => D.map fun f =>
      (transcript (first width ∘ f ∘ tag g ∘ pad) a).1) (·=true)
    |win G - prob (R.map fun f => (transcript f a).1) (·=true)| ≤ |win G - win U| +
      (δ + (Q:ℝ)^2*((L+1:ℕ):ℝ)^2/2^n + (Q.choose 2 : ℝ)/2^n) := by
  let lifted := forward pad (truncate width a)
  have depth (f : Input n L → Block n) : (record f lifted).2.length ≤ Q := by
    have he := congrArg (fun z : Bool × List (Input n L) => z.2.length) (erases f lifted)
    simpa [lifted,forward_trace,trace] using he.trans_le (by simpa [lifted,forward_trace,trace] using limit (first width ∘ f ∘ pad))
  have hh := EncryptedCBCGame.security F G space δ hn inner lifted depth
  dsimp only at hh ⊢
  have hm := uniform width pad
  rw [←hm,PMF.map_comp]
  simpa only [lifted,forward_trace,trace,Function.comp_def] using hh.2

end Foundations.TruncatedCBC
