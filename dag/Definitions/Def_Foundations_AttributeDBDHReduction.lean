import Definitions.Def_Foundations_AttributeDBDHWire
import Definitions.Def_Foundations_BLSExchangeClosed

/-! # Selective attribute FE games against the actual DBDH challenge laws
The distinguisher decodes the four published source elements and the target,
samples independent nonzero attribute exponents and runs the two-phase
policy-key client. These are semantic kernels; their machine realization is
a separate resource obligation. -/
set_option maxHeartbeats 1000000
namespace Foundations.AttributeDBDHReduction
open Cslib Pairing PairingFunctionalEvaluation AttributePairingFE AttributePairingCipher AttributeDBDHKeys
open AttributeDBDHView AttributeDBDHGame AttributeDBDHWire
variable (P : Certified.Params) {I : Type} [Fintype I] [DecidableEq I]
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩
noncomputable def units := Probability.PMF.uniformOfFintype (I → (F P)ˣ)
noncomputable def evalView (S : I → Bool) (adv : Adversary (I:=I) P) (bit : Bool) (input : Input) :=
  (units (I:=I) P).bind fun r => simulation P S (fun i => r i) input.a input.b input.a₂ input.c input.z adv bit
noncomputable def reader (S : I → Bool) (adv : Adversary (I:=I) P) (bit : Bool) (w : W) :=
  evalView P S adv bit (repaired P (unpack P w))
noncomputable def chosen (S : I → Bool) (adv : Adversary (I:=I) P) (bit : Bool) (b : F P) :=
  (Probability.PMF.uniformOfFintype ((I → (F P)ˣ) × F P)).bind fun v =>
    experiment P S (publicKey P (fun i => v.1 i) v.2) (fun p => honest P (fun i => v.1 i) p v.2)
      (fun m => encrypt P (publicKey P (fun i => v.1 i) v.2) S b (target P m)) adv bit
theorem converted (S : I → Bool) (adv : Adversary (I:=I) P) (bit : Bool) (a b : F P) :
    (uniform P).bind (fun c => evalView P S adv bit
      (repaired P ⟨source P a,twist P a,source P b,twist P c,target P (a*b*c)⟩)) = chosen P S adv bit b := by
  let a' := nonzero P a
  let unitA := Units.mk0 a' (pos P a)
  have h (r : I → (F P)ˣ) (i : I) : (↑(if S i then r i else unitA*r i) : F P)=exponent P S (fun j => r j) a' i := by
    cases e : S i <;> simp [e,exponent,unitA]
  unfold evalView chosen
  simp only [repaired_real,real_game P S _ (fun i => Units.ne_zero _) _ _ _ (pos P a)]
  conv_rhs => rw [←setup_distribution P S unitA,PMF.bind_map,←Probability.PMF.uniformOfFintype_prod]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def,setupEquiv,h,Units.val_mk0,unitA]
  rw [PMF.bind_comm (uniform P)]
  apply congrArg (PMF.bind (units P))
  funext r
  apply congrArg (PMF.bind (uniform P))
  funext c
  change _ = experiment P S (publicKey P (fun i => ↑(if S i then r i else unitA*r i)) (a'*c))
    (fun p => honest P (fun i => ↑(if S i then r i else unitA*r i)) p (a'*c))
    (fun m => encrypt P (publicKey P (fun i => ↑(if S i then r i else unitA*r i)) (a'*c)) S b (target P m)) adv bit
  simp only [h]
  rfl
theorem scalars : Pairing.scalar P.val=(uniform P).map ZMod.val := by
  rw [BLSReference.scalar_law]
  let e : BLSGroupROM.Scalar P ≃ F P :=
    ⟨fun i => i.val,fun z => ⟨z.val,ZMod.val_lt _⟩,fun i => Fin.ext (BLSExchangeClosed.value P i),fun z => by simp⟩
  have eq := Probability.PMF.uniformOfFintype_map_equiv e
  change _ = (Probability.PMF.uniformOfFintype (F P)).map ZMod.val
  rw [←eq,PMF.map_comp]
  congr 1
  funext i
  exact (BLSExchangeClosed.value P i).symm
noncomputable def actual (S : I → Bool) (adv : Adversary (I:=I) P) (bit : Bool) :=
  (uniform P).bind (chosen P S adv bit)
theorem real_law (S : I → Bool) (adv : Adversary (I:=I) P) (bit : Bool) :
    ((bdhSample P.val).map (fun (w,z) => w++z)).bind (reader P S adv bit)=actual P S adv bit := by
  unfold bdhSample reader actual
  simp only [scalars,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
    PMF.bind_map,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
  have mult (a b c : F P) : a.val*b.val*c.val %P.val.q=(a*b*c).val := by simp [ZMod.val_mul,Nat.mod_mul_mod]
  simp only [mult,unpack_law,converted,PMF.bind_const]
private theorem fixedRandom (S : I → Bool) (adv : Adversary (I:=I) P) (a b c : F P) :
    let v (z : F P) := repaired P ⟨source P a,twist P a,source P b,twist P c,target P z⟩
    (uniform P).bind (fun z => evalView P S adv false (v z)) =
      (uniform P).bind (fun z => evalView P S adv true (v z)) := by
  dsimp only
  by_cases h : a=0
  · subst a
    simp only [repaired,ite_true,pair,plus,evalView]
    have dist : (uniform P).map (Equiv.addRight (b*c))=uniform P := Probability.PMF.uniformOfFintype_map_equiv _
    rw [PMF.bind_comm (uniform P) (units P),PMF.bind_comm (uniform P) (units P)]
    apply congrArg (PMF.bind _)
    funext r
    have replace (f : F P → PMF Bool) : (uniform P).bind (fun z => f (z+b*c))=(uniform P).bind f := by
      exact (PMF.bind_map (uniform P) (Equiv.addRight (b*c)) f).symm.trans (congrArg (fun m => m.bind f) dist)
    let sim (bit : Bool) (z : F P) := simulation P S (fun i => (r i : F P)) (source P 1) (source P b) (twist P 1) (twist P c) (target P z) adv bit
    change (uniform P).bind (fun z => sim false (z+b*c)) = (uniform P).bind (fun z => sim true (z+b*c))
    rw [replace (sim false),replace (sim true)]
    exact ideal_game P S _ _ _ _ _ adv
  · simp only [repaired,src_zero,h,ite_false,evalView]
    rw [PMF.bind_comm (uniform P) (units P),PMF.bind_comm (uniform P) (units P)]
    exact congrArg (PMF.bind _) (funext fun r => ideal_game P S (fun i => (r i : F P)) _ _ _ _ adv)
theorem random_law (S : I → Bool) (adv : Adversary (I:=I) P) :
    (dbdhIdeal P.val).bind (reader P S adv false) = (dbdhIdeal P.val).bind (reader P S adv true) := by
  unfold dbdhIdeal reader
  simp only [scalars,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.bind_bind,
    PMF.pure_bind,PMF.bind_map,Function.comp_def,unpack_law]
  apply congrArg (PMF.bind (uniform P)); funext a
  apply congrArg (PMF.bind (uniform P)); funext b
  apply congrArg (PMF.bind (uniform P)); funext c
  exact fixedRandom P S adv a b c
end Foundations.AttributeDBDHReduction
