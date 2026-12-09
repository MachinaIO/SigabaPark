import Definitions.Def_Foundations_ThresholdElGamalFullCPA
import Definitions.Def_Foundations_ThresholdGSValidation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-! Theorem 22.7: conditional GS threshold reduction, relative to the
ordinary AD-only strong-CCA game. Both games maintain the list of associated
data used in challenge queries. Key derivation, tagging, and ciphertext
validation are fixed functions shared by both challengers. -/
namespace Foundations.ThresholdGSReduction
open Cslib Cslib.Crypto.Protocols.SecretSharing Foundations.ThresholdElGamalFull
variable {q N : ℕ} [Fact q.Prime] {G M C K D : Type} [CommGroup G] [DecidableEq D]

abbrev CT (G C : Type) := G × C × G
abbrev Q (M G C D : Type) := Sum (M × M × D) (CT G C × D)
def Repl (G C X : Type) {M D : Type} : Q M G C D → Type
  | .inl _ => CT G C
  | .inr _ => X

/-- Equation (22.1): the ciphertext tag shares the encapsulation exponent. -/
noncomputable def validTag (g : G) (tag : G → D → G) (ct : CT G C) (d : D) : Bool :=
  open scoped Classical in decide (ThresholdGSValidation.dh (q := q) g ct.1 (tag ct.1 d) ct.2.2)

theorem honest_tag (g : G) (tag : G → D → G) (r : ZMod q) (e : C) (d : D) :
    validTag (q := q) g tag (power g r,e,power (tag (power g r) d) r) d=true := by
  classical
  exact decide_eq_true ⟨r,rfl,rfl⟩

noncomputable def encrypt (c : Cipher G M C K) (tag : G → D → G) (g pk : G) (m : M) (d : D) :
    ProbComp (CT G C) := do
  let β ← ProbComp.uniform (ZMod q)
  let (v,e) ← ciphertext c g pk m β
  pure (v,e,power (tag v d) β)

noncomputable def oracle {X : Type} (c : Cipher G M C K) (tag : G → D → G)
    (valid : CT G C → D → Bool) (g pk : G) (b : Bool) (reject : X) (respond : G → X) :
    (z : Q M G C D) → StateT (Finset D) PMF (Repl G C X z)
  | .inl (m₀,m₁,d),s => (ProbComp.eval (encrypt (q := q) c tag g pk (if b then m₁ else m₀) d)).map
      (fun o => (o,insert d s))
  | .inr (ct,d),s => PMF.pure ((if d ∈ s ∨ valid ct d = false then reject else respond ct.1),s)

abbrev Adv (q : ℕ) (L : Finset (Fin N)) (G M C D : Type) := G → (Fin N → G) → (L → ZMod q) →
  ProbOracleComp (Repl (M := M) (D := D) G C (Fin N → Option G)) Bool

noncomputable def threshold (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (c : Cipher G M C K) (tag : G → D → G) (valid : CT G C → D → Bool) (g : G)
    (A : Adv q L G M C D) (b : Bool) : PMF (Bool × Finset D) := do
  let a ← Probability.PMF.uniformOfFintype (ZMod q)
  let r ← Probability.PMF.uniformOfFintype (Shamir.Randomness p)
  let sk := Shamir.share p r a
  let pk := power g a
  ProbOracleComp.runWith (oracle (q := q) c tag valid g pk b (fun _ : Fin N => none)
    (fun v i => some (power v (sk i)))) (A pk (fun i => power g (sk i)) (fun j => sk j)) ∅

noncomputable def ordinary (c : Cipher G M C K) (tag : G → D → G) (valid : CT G C → D → Bool)
    (g : G) (B : G → ProbOracleComp (Repl (M := M) (D := D) G C (Option G)) Bool) (b : Bool) :
    PMF (Bool × Finset D) := do
  let a ← Probability.PMF.uniformOfFintype (ZMod q)
  ProbOracleComp.runWith (oracle (q := q) c tag valid g (power g a) b none
    (fun v => some (power v a))) (B (power g a)) ∅

noncomputable def handler (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (w : L → ZMod q) :
    (z : Q M G C D) → ProbOracleComp (Repl (M := M) (D := D) G C (Option G))
      (Repl G C (Fin N → Option G) z)
  | .inl x => ProbOracleComp.query (spec := Repl (M := M) (D := D) G C (Option G)) (Sum.inl x)
  | .inr (ct,d) => (fun (v : Option G) (i : Fin N) => v.map (fun u => publicShares p L ct.1 u w i)) <$>
      (ProbOracleComp.query (spec := Repl (M := M) (D := D) G C (Option G)) (Sum.inr (ct,d)) : ProbOracleComp (Repl (M := M) (D := D) G C (Option G)) _)

noncomputable def reduction (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (g : G)
    (A : Adv q L G M C D) (pk : G) : ProbOracleComp (Repl (M := M) (D := D) G C (Option G)) Bool := do
  let r ← ProbOracleComp.sample (ProbComp.uniform (Shamir.Randomness p))
  let w := fun j : L => Shamir.share p r 0 j
  ProbOracleComp.simulate (handler p L w) (A pk (publicShares p L g pk w) w)

theorem reduction_law (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (c : Cipher G M C K) (tag : G → D → G) (valid : CT G C → D → Bool) (g : G) (hg : ∀ v : G, v^q=1)
    (A : Adv q L G M C D) (b : Bool) :
    ordinary (q := q) c tag valid g (reduction p L g A) b = threshold p L c tag valid g A b := by
  unfold ordinary threshold
  apply Probability.PMF.bind_congr_on_support
  intro a _
  let pk := power g a
  let view := fun (a : ZMod q) (r : Shamir.Randomness p) (j : L) => Shamir.share p r a j
  let O := oracle (q := q) c tag valid g pk b none (fun v => some (power v a))
  let finish := fun w : L → ZMod q => ProbOracleComp.runWith O
    (ProbOracleComp.simulate (handler p L w) (A pk (publicShares p L g pk w) w)) ∅
  have he := Shamir.view_indist_of_tailSampler p (Shamir.uniformTailSampler p) L
    (show ¬Shamir.authorized p L by unfold Shamir.authorized;omega) 0 a
  change PMF.map (view 0) _ = PMF.map (view a) _ at he
  have hh := congrArg (fun μ : PMF (L → ZMod q) => μ.bind finish) he
  simp only [PMF.bind_map] at hh
  unfold reduction
  rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,ProbComp.eval_uniform,PMF.bind_map]
  refine hh.trans ?_
  apply Probability.PMF.bind_congr_on_support
  intro r _
  let sk := Shamir.share p r a
  have hp (v : G) : publicShares p L v (power v a) (view a r) = fun i => power v (sk i) :=
    funext (publicShares_real p L hL v (hg v) a r)
  dsimp only [Function.comp_apply,finish]
  rw [ProbOracleComp.runWith_simulate,hp g]
  congr 1
  funext z st
  cases z with
  | inl x => rcases x with ⟨m₀,m₁,d⟩; exact ProbOracleComp.runWith_query .. 
  | inr x =>
    rcases x with ⟨ct,d⟩
    unfold handler
    let f := fun (v : Option G) (i : Fin N) => v.map (fun u => publicShares p L ct.1 u (view a r) i)
    let z : Q M G C D := Sum.inr (ct,d)
    change ProbOracleComp.runWith O (f <$> ProbOracleComp.query (spec := Repl (M := M) (D := D) G C (Option G)) z) st = _
    rw [ProbOracleComp.runWith_map O f (ProbOracleComp.query z) st]
    refine (congrArg (PMF.map (Prod.map f id)) (ProbOracleComp.runWith_query O z st)).trans ?_
    dsimp only [f,z]
    simp only [O,oracle]
    refine (PMF.pure_map _ _).trans ?_
    by_cases h : d ∈ st ∨ valid ct d = false <;> simp [h,Prod.map,hp,sk,pk] <;> rfl

end Foundations.ThresholdGSReduction
