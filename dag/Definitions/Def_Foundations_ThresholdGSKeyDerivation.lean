import Definitions.Def_Foundations_ThresholdGSReduction

/-! In the plain model the linear one-more DH assumption alone supplies
no property of the specified key derivation function. Even a perfectly
private one-time payload cipher can reveal the bit at the first challenge.
This checks the hypothesis needed beyond the group assumption. -/
set_option backward.isDefEq.respectTransparency false
namespace Foundations.ThresholdGSKeyDerivation
open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ThresholdGSReduction
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

def payload (G : Type) : Cipher G Bool Bool Bool :=
  ⟨fun _ _ => false,fun k m => pure (k ^^ m),fun k c => k ^^ c⟩

theorem perfect (m : Bool) :
    (uniformOfFintype Bool).bind (fun k => ProbComp.eval ((payload G).encrypt k m))=uniformOfFintype Bool := by
  let e : Bool ≃ Bool := ⟨(· ^^ m),(· ^^ m),by intro x;cases x <;> cases m <;> rfl,
    by intro x;cases x <;> cases m <;> rfl⟩
  change ((uniformOfFintype Bool).bind (PMF.pure ∘ e))=_
  rw [PMF.bind_pure_comp,uniformOfFintype_map_equiv]

def readBit (L : Finset (Fin N)) : Adv q L G Bool Bool Unit :=
  fun _ _ _ => (fun c : CT G Bool => c.2.1) <$> (ProbOracleComp.query (spec:=Repl (M:=Bool) (D:=Unit)
    G Bool (Fin N → Option G)) (.inl (false,true,())))

theorem disclosed (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (g : G)
    (tag : G → Unit → G) (b : Bool) :
    (threshold p L (payload G) tag (validTag (q:=q) g tag) g (readBit L) b).map Prod.fst=PMF.pure b := by
  unfold threshold
  simp only [PMF.map_bind,Function.comp_def]
  have localLaw (a : ZMod q) (r : Shamir.Randomness p) :
      let O := oracle (q:=q) (payload G) tag (validTag (q:=q) g tag) g (power g a) b (fun _ : Fin N => none)
        (fun v i => some (power v (Shamir.share p r a i)))
      (ProbOracleComp.runWith O (readBit L (power g a) (fun i => power g (Shamir.share p r a i))
        (fun j => Shamir.share p r a j)) ∅).map Prod.fst=PMF.pure b := by
    intro O
    unfold readBit
    let spec := Repl (M:=Bool) (D:=Unit) G Bool (Fin N → Option G)
    let query := ProbOracleComp.query (spec:=spec) (.inl (false,true,()))
    rw [ProbOracleComp.runWith_map O (fun c : CT G Bool => c.2.1) query ∅]
    have queryLaw : ProbOracleComp.runWith O query ∅=O (.inl (false,true,())) ∅ :=
      ProbOracleComp.runWith_query (spec:=spec) O (.inl (false,true,())) ∅
    erw [queryLaw]
    unfold O
    cases b <;> simp [oracle,encrypt,ciphertext,payload,ProbComp.eval_bind,ProbComp.eval_map,ProbComp.eval_pure,
      PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,Prod.map]
    all_goals
      exact PMF.map_const ..
  simp only [bind,PMF.map_bind,Function.comp_def,localLaw,PMF.bind_const]

end Foundations.ThresholdGSKeyDerivation
