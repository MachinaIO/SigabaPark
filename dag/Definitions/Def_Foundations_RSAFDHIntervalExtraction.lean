import Definitions.Def_Foundations_RSAFDHDynamicRecovery
/-! # Native recovery on every winning RSA reveal transcript
A nonunit blinder can reveal a factor even if the supplied candidate is not
a power preimage of its exposed coordinate. Both cases of the semantic
removal procedure imply native inversion. -/
namespace Foundations.RSAFDHIntervalExtraction
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSATDF
theorem winning {n : ℕ} [NeZero n] (rp : RSA.Params) (bs : Finset ℕ) (p q x a v : ℕ)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (pq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (eq : n=p*q)
    (hx : x<n) (apos : 0<a) (hal : a<n) (hv : v<n)
    (wins : (RSARevealResidues.remove rp.e ((x:ZMod n)^rp.e) (a:ZMod n) (v:ZMod n))^rp.e=(x:ZMod n)^rp.e) :
    (RSARevealRecovery.machine rp bs).M.run
      (encodeTuple (RSARevealRecovery.ws (2*rp.primeBits) a n (x^rp.e%n) v))=
        PMF.pure (toBits (2*rp.primeBits) x) := by
  by_cases unit : IsUnit (a:ZMod n)
  · rw [RSARevealResidues.remove,dif_pos unit,mul_pow] at wins
    apply RSAFDHDynamicRecovery.recover rp bs p q x a v ha hg hb pq eq hx apos hal hv
    calc (v:ZMod n)^rp.e = ((a:ZMod n)^rp.e*(unit.unit⁻¹: (ZMod n)ˣ)^rp.e)*(v:ZMod n)^rp.e := by
           have cancel : (a:ZMod n)*(↑unit.unit⁻¹:ZMod n)=1 :=
             (congrArg (fun b : ZMod n => b * (↑unit.unit⁻¹ : ZMod n)) unit.unit_spec.symm).trans unit.unit.mul_inv
           rw [←mul_pow,cancel,one_pow,one_mul]
         _ = _ := by rw [←wins];ring
  · subst n
    apply RSARevealRecovery.factor rp bs p q x a v ha hg hb pq hx apos hal
    exact fun cop => unit ⟨ZMod.unitOfCoprime a cop,ZMod.coe_unitOfCoprime ..⟩
end Foundations.RSAFDHIntervalExtraction
