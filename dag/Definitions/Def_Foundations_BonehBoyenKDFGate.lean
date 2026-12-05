import Definitions.Def_Foundations_BonehBoyenSelectiveKDF
import Definitions.Def_Foundations_BLSVerifyMachine

/-! # Clocked membership test for the selective KDF header
Check e(g₁,Y)=e([κ]g₁,X) using the supplied pairing evaluator twice.
The machine sees only X, Y and the public point for its own setup shift.
This checks the entire graph of Y=[κ]X, including X at infinity.
-/
namespace Foundations.BonehBoyen.KDFGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing PuncturedPoints BLSPairingCalls
open ShamirRoot RSAHashWires RSAHashStages
abbrev scalar (P : CP) (x : F P) : BLSGroupROM.Scalar P := ⟨x.val,ZMod.val_lt x⟩

def input (P : CP) (κ : F P) (x y : Word) :=
  encodeTuple [encodeTuple [P.val.g1 1,y],encodeTuple [P.val.g1 κ.val,x]]
noncomputable def gate (P : CP) (E : Evaluator P.val) :=
  BLSVerifyMachine.verify (BLSVerifyMachine.inputLen P) (BLSVerifyMachine.targetLen P) E.machine
noncomputable def test (P : CP) (E : Evaluator P.val) (κ : F P) (x y : Word) : PMF Bool :=
  ((gate P E).M.run (input P κ x y)).map fun v => decide (v=encodeTuple [[true]])

theorem cost : ∃ K d : ℕ, ∀ (P : CP) (E : Evaluator P.val),
    (gate P E).M.cost ≤ K*(BLSVerifyMachine.inputLen P+BLSVerifyMachine.targetLen P+pairCost E+1)^d := by
  obtain ⟨K,d,h⟩ := BLSVerifyMachine.uniform_cost
  exact ⟨K,d,fun P E => h _ _ _⟩

theorem run (P : CP) (E : Evaluator P.val) (κ r s : F P) :
    (gate P E).M.run (input P κ (P.val.g2 r.val) (P.val.g2 s.val)) =
      PMF.pure (encodeTuple [[decide (s=κ*r)]]) := by
  let c := (one P,scalar P s)
  let d := (scalar P κ,scalar P r)
  have eq (v : Call P) : result P v=P.val.encGT (P.val.pow P.val.gtGen (v.1.val*v.2.val)) :=
    congrArg _ (P.property.2 v.1 v.2)
  have flip : result P c=result P (scalar P s,one P) := by rw [eq,eq];simp [c,one]
  have hp := (Params.primes_of_check P.property.1).1.pos
  have iff : result P d=result P c ↔ s=κ*r := by
    rw [flip,eq,eq]
    simp only [one,Nat.mul_one]
    constructor
    · intro h
      have hv := (Target.faithful P (scalar P s) (scalar P κ) (scalar P r)).mp
        (BLSVerifyMachine.encoding_injective P (Target.reduced_pow _ hp _ _) (Target.reduced_pow _ hp _ _) h.symm)
      apply ZMod.val_injective
      exact hv.trans (ZMod.val_mul ..).symm
    · intro h
      apply congrArg _
      apply Eq.symm
      apply (Target.faithful P (scalar P s) (scalar P κ) (scalar P r)).mpr
      simpa [scalar,ZMod.val_mul] using congrArg ZMod.val h
  have checked := BLSVerifyMachine.run _ _ E.machine (argument P c) (argument P d) (result P c) (result P d)
    (BLSVerifyMachine.argument_len ..) (BLSVerifyMachine.argument_len ..)
    (BLSVerifyMachine.result_len ..) (BLSVerifyMachine.result_len ..)
    (E.law _ _) (E.law _ _)
  simp only [propext iff] at checked
  exact checked

theorem law (P : CP) (E : Evaluator P.val) (κ r s : F P) :
    test P E κ (P.val.g2 r.val) (P.val.g2 s.val)=PMF.pure (decide (s=κ*r)) := by
  rw [test,run,PMF.pure_map]
  by_cases h : s=κ*r <;> simp [h,encodeTuple_cons,encodeTuple_nil]

theorem public_injective (P : CP) : Function.Injective (SelectiveKDF.X P) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  have dec (a b : F P) : decodeArgs 2 (SelectiveKDF.X P (a,b))=some [P.val.g2 a.val,P.val.g2 b.val] :=
    CPACipher.decodeArgs_encodeTuple [P.val.g2 a.val,P.val.g2 b.val]
  have ds := congrArg (decodeArgs 2) eq
  rw [dec,dec] at ds
  simp only [Option.some.injEq,List.cons.injEq,and_true,true_and] at ds
  exact Prod.ext (ZMod.val_injective _ (congrArg Fin.val (BLSKeyEncoding.unique P (scalar P x) (scalar P u) ds.1)))
    (ZMod.val_injective _ (congrArg Fin.val (BLSKeyEncoding.unique P (scalar P y) (scalar P v) ds.2)))

theorem target_injective (P : CP) : Function.Injective (SelectiveKDF.Y P) := by
  intro x y eq
  have hp := (Params.primes_of_check P.property.1).1.pos
  have same := BLSVerifyMachine.encoding_injective P (Target.reduced_pow _ hp _ x.val)
    (Target.reduced_pow _ hp _ y.val) eq
  apply ZMod.val_injective
  simpa [Nat.mod_eq_of_lt (ZMod.val_lt x),Nat.mod_eq_of_lt (ZMod.val_lt y)] using
    (Target.powers_eq_iff P.val P.property.1 x.val y.val).mp same

theorem adaptive (P : CP) (p : IBE.Params) (E : Evaluator P.val) (C : Selective.Components)
    (H k : ℕ) (fake b : Bool) (κ : F P) (decode : Word → Option (F P)) (A : Machine 3)
    (out : Word × Option (F P × Bool)) :
    let run := SelectiveKDF.client P p C decode κ b A
    ((KDF.challenge (SelectiveKDF.params P H k) C.kdf fake).bind
      (SelectiveKDF.onTicket (test P E κ) run)) (some out) =
      (P.val.q : ENNReal)⁻¹ * SelectiveKDF.matched P H k C.kdf fake κ run out :=
  SelectiveKDF.mass _ _ _ _ _ (public_injective P) (target_injective P) _ _ (law P E κ) _ _

end Foundations.BonehBoyen.KDFGate
