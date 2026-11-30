import Definitions.Def_Foundations_FSElGamalBatch
import Definitions.Def_Foundations_ResidueMaskSampling

/-! # Multiplicative ElGamal challenge under the stable DDH distributions
Each decision experiment parses the actual concatenated DDH challenge, obtains messages
from the retained adversary state, and continues with the selected masked group element.
A uniform independent third component makes the complete continuation law identical
for both choices. This hop applies after replacing batch decryption with a public simulator. -/
namespace Foundations.FSElGamalDDH
open SigabaNeo Cslib ROM DLog NumberKit SigabaNeo.Lattices.Algo

theorem mask (P : ZpParams) (hv : P.Valid) (m : Schnorr.Stmt P) :
    P.desc.expLaw.map (fun a => (m.val : ZMod P.p)*Schnorr.gen P^a) =
    P.desc.expLaw.map (fun a => Schnorr.gen P^a) := by
  letI : NeZero P.q := ⟨hv.2.1.ne_zero⟩
  obtain ⟨d,hd⟩ := Schnorr.stmt_cast m
  let f := fun a : ZMod P.q => Schnorr.gen P^a.val
  let U := Probability.PMF.uniformOfFintype (ZMod P.q)
  have plain : P.desc.expLaw.map (fun a => Schnorr.gen P^a) = U.map f := by
    rw [show U = (uniformZ P.q).map (fun a : ℕ => (a : ZMod P.q)) from (ResidueMaskSampling.cast_uniform _).symm,
      PMF.map_comp]
    rw [DH.expLaw_eq]
    congr 1
    funext a
    simp [f,Function.comp_def,ZMod.val_natCast,Schnorr.gen_pow_mod hv]
  have masked : P.desc.expLaw.map (fun a => (m.val : ZMod P.p)*Schnorr.gen P^a) =
      (P.desc.expLaw.map (fun a => Schnorr.gen P^a)).map (fun x => (m.val : ZMod P.p)*x) := by rw [PMF.map_comp]; rfl
  rw [masked,plain]
  have shift : U.map (fun x => (d:ZMod P.q)+x) = U :=
    Probability.PMF.uniformOfFintype_map_equiv (Equiv.addLeft (d:ZMod P.q))
  conv_rhs => rw [← shift]
  simp only [PMF.map_comp,Function.comp_def,hd]
  congr 1
  funext x
  simp [f,ZMod.val_add,ZMod.val_natCast,Schnorr.gen_pow_mod hv,pow_add]

variable {S : Type} (P : ZpParams)
    (messages : Word → PMF (S × Schnorr.Stmt P × Schnorr.Stmt P))
    (next : S → Word → Word → ZMod P.p → PMF Bool)

noncomputable def run (bit : Bool) (u v maskWord : Word) :=
  (messages u).bind fun r => next r.1 u v
    ((if bit then r.2.2.val else r.2.1.val : ℕ)*(val maskWord : ZMod P.p))

noncomputable def test (bit : Bool) (raw : Word) :=
  run P messages next bit (raw.take P.width) ((raw.drop P.width).take P.width) ((raw.drop P.width).drop P.width)

theorem parse (bit : Bool) (a b c : ℕ) :
    test P messages next bit (P.elt a ++ P.elt b ++ P.elt c) =
    run P messages next bit (P.elt a) (P.elt b) (P.elt c) := by
  have h (i : ℕ) := DH.length_elt P i
  simp only [test,List.append_assoc,← h a,List.take_left,List.drop_left]
  rw [h a,← h b,List.take_left,List.drop_left]

noncomputable def real (bit : Bool) :=
  P.desc.expLaw.bind fun a => P.desc.expLaw.bind fun b =>
    run P messages next bit (P.elt a) (P.elt b) (P.elt (a*b%P.q))

theorem real_eq (bit : Bool) :
    P.desc.ddhReal.bind (test P messages next bit) = real P messages next bit := by
  have e : P.desc.ddhReal = P.desc.expLaw.bind fun a => P.desc.expLaw.bind fun b => PMF.pure
      (P.elt a ++ P.elt b ++ P.elt (a*b%P.q)) := rfl
  simp only [e,real,PMF.bind_bind,PMF.pure_bind,parse]

theorem erased (hv : P.Valid) :
    P.desc.ddhIdeal.bind (test P messages next false) =
    P.desc.ddhIdeal.bind (test P messages next true) := by
  have e : P.desc.ddhIdeal = P.desc.expLaw.bind fun a => P.desc.expLaw.bind fun b => P.desc.expLaw.bind fun c =>
      PMF.pure (P.elt a ++ P.elt b ++ P.elt c) := rfl
  simp only [e,PMF.bind_bind,PMF.pure_bind,parse,run]
  apply congrArg
  funext a
  apply congrArg
  funext b
  rw [PMF.bind_comm P.desc.expLaw (messages (P.elt a)),PMF.bind_comm P.desc.expLaw (messages (P.elt a))]
  apply congrArg
  funext r
  have v (c : ℕ) : (val (P.elt c) : ZMod P.p) = Schnorr.gen P ^ c := by
    rw [DHM.DHImpl.val_elt hv,ZMod.natCast_mod,Nat.cast_pow]
  simp only [Bool.false_eq_true,ite_false,ite_true,v]
  have eq := (mask P hv r.2.1).trans (mask P hv r.2.2).symm
  simpa [PMF.bind_map,Function.comp_def] using congrArg (fun law => PMF.bind law (next r.1 (P.elt a) (P.elt b))) eq

/-- The masked challenge's distinguishing advantage is bounded by the sum of the
two explicit tests on Attack Game 10.6, one for each left-or-right message bit. -/
theorem bound (hv : P.Valid) :
    Crypto.Game.advantage (real P messages next false) (real P messages next true) ≤
      Crypto.Game.advantage (P.desc.ddhReal.bind (test P messages next false))
        (P.desc.ddhIdeal.bind (test P messages next false)) +
      Crypto.Game.advantage (P.desc.ddhIdeal.bind (test P messages next true))
        (P.desc.ddhReal.bind (test P messages next true)) := by
  rw [← real_eq,← real_eq,← erased P messages next hv]
  exact Crypto.Game.advantage_triangle _ _ _

end Foundations.FSElGamalDDH
