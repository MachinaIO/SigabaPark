import Definitions.Def_Foundations_BonehBoyenSigningSlot
import Definitions.Def_Foundations_BonehBoyenSGOracle

/-! # Native adaptive strong forgery with the installed PRF signer
All signature queries pass through the signing slot. Its real-PRF transcript
includes the exact signed-pair journal, malformed requests, the query limit,
and the installed signature verifier. The key generation hypothesis specifies
the distribution of the two unchanged slots' key material.
-/
namespace Foundations.BonehBoyen.SGNativePRF
open SigabaNeo SigabaNeo.Lattices.Algo Cslib
open AdaptiveForgery
abbrev Keys (g : Group) := Word × Fin g.q × Fin g.q × Word
def pair (g : Group) (x : Keys g) := (x.1,SGMachine.keyWord g x.2.1 x.2.2.1 x.2.2.2)

noncomputable def full (g : Group) (p : Signature.Params) (q : PRF.Params) (I : Impl PRF.sig)
    (V : Impl Signature.sig) (Q : ℕ) (D : PMF (Keys g)) (A : Machine 1) :=
  D.bind fun x =>
    let P := A.machine.runOracle A.time (encodeTuple [Signature.paramsWord p,x.1])
    let client := SGOracle.client g p Q x.2.1 x.2.2.1 P []
    ((ProbOracleComp.runWith (PRF.evalOracle q.inLen (PRF.eval q I x.2.2.2)) client ()).map Prod.fst).bind
      (verdict p V x.1)

theorem forgery (g : Group) (hv : g.curve.Valid) (hq : 1<g.q) (p : Signature.Params)
    (q : PRF.Params) (I : Impl PRF.sig) (wf : PRF.WellFormed q I)
    (hin : Sampler.width g.q=q.inLen) (hout : CurveField.W g.q≤q.outLen)
    (l Q : ℕ) (hl : l≤g.q.log2) (lens : ∀ m, Signature.IsMsg p m → m.length=l)
    (other : Impl Signature.sig) (D : PMF (Keys g))
    (keys : ∀ x ∈ D.support, x.2.2.2.length=q.keyLen) (A : Machine 1)
    (gen : Signature.keyGen p (SigningSlot.install other (SGMachine.stage g q I (Signature.paramsWord p).length l))=D.map (pair g)) :
    let V := SigningSlot.install other (SGMachine.stage g q I (Signature.paramsWord p).length l)
    Signature.forgeExp p V (some Q) A=full g p q I V Q D A := by
  dsimp only
  let V := SigningSlot.install other (SGMachine.stage g q I (Signature.paramsWord p).length l)
  rw [Signature.forgeExp,gen,PMF.bind_map,full]
  apply RSATDF.MachAssembly.bind_congr_support
  intro x hx
  dsimp only [Function.comp_apply]
  rw [SGOracle.adaptive_prf g p Q q.inLen x.2.1 x.2.2.1 hin]
  have eq : Signature.signOracle p V (some Q) (pair g x).2=
      oracle p Q (SGOracle.law g x.2.1 x.2.2.1 (PRF.eval q I x.2.2.2)) := by
    rw [←native]
    funext r j
    by_cases ok : Signature.IsMsg p r.2 ∧ j.length<Q
    · have len := lens _ ok.1
      have small : val r.2<2^l := by rw [←len];exact val_lt _
      let m : Fin g.q := ⟨val r.2,small.trans_le ((Nat.pow_le_pow_right (by decide) hl).trans (Nat.log2_self_le (by omega)))⟩
      have enc : toBits l m.val=r.2 := by rw [←len];exact toBits_val _
      have sig := (SigningSlot.sg g hv hq q I wf hin hout p other x.2.2.2 (keys x hx) l hl x.2.1 x.2.2.1 m small).2
      rw [enc] at sig
      simp only [oracle,ok,ite_true,SGOracle.real]
      rw [show Signature.sign p V (pair g x).2 r.2=_ from sig]
    · simp [oracle,ok]
  change ((A.runWith (Signature.signOracle p V (some Q) (pair g x).2) _ []).bind _) = _
  rw [eq]
  rfl
end Foundations.BonehBoyen.SGNativePRF
