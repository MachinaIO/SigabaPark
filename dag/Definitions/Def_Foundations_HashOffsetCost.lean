import Definitions.Def_Foundations_HashOffsetImpl

namespace Foundations.HashOffsetImpl
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP GGMHM ElGamalM HashOffsetTape

def costBound (N H : ℕ) :=
  let S := HashAuthMachine.stageCost N
  (250000000000*S*(500000*S*S)*(4*(32*N+32)+15921400))*(500000*H*S)

theorem cost (k n : ℕ) (lens : Finset ℕ) (ε : ℚ) (I : Impl UHF.sig) :
    UHF.cost (impl k n lens ε I) ≤ costBound
      (limit k n (UHF.boundParamsWord (target k n lens ε))
        (UHF.dufParamsWord (source k lens n ε)) lens (I.machine UHF.Alg.hash).time) (UHF.cost I) := by
  let M := I.machine UHF.Alg.hash
  let a := UHF.boundParamsWord (target k n lens ε)
  let b := UHF.dufParamsWord (source k lens n ε)
  let N := limit k n a b lens M.time
  have hN : N = 8*(k+n+a.length+b.length+lens.sup id+M.time+1)+8 := rfl
  let S := HashAuthMachine.stageCost N
  have stage (P : Prog 42) (h : P.LoopFree) (l : ℕ) (hl : l+pcount P+2 ≤ 256*(N+1)) :
      (boundedM P l).cost ≤ S :=
    (cost_boundedM_le P h l).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
  have hp : (boundedM (pre k N b) N).cost ≤ S := by
    apply stage _ (pre_shape ..).1
    simp [pre,pcount,pcount_rdL,pcount_mvL,pcount_putW,pcount_frmL]; omega
  have hd : (boundedM (HashAuthMachine.decodeP M.time) M.time).cost ≤ S := by
    apply stage _ (lf_dec1P ..)
    simp [HashAuthMachine.decodeP,pcount_dec1P]; omega
  have ha : (HashOffsetTape.machine n N).cost ≤ S := by
    apply stage _ (HashOffsetTape.shape ..).1
    simp [HashOffsetTape.program,pcount,pcount_rdL,CWA.pcount_addP]; omega
  have hw : (boundedM (frmL 41 n [0]) n).cost ≤ S := by
    apply stage _ (lf_frmL ..)
    simp [pcount_frmL]; omega
  have hM : M.cost = UHF.cost I := rfl
  have hd' : (HashAuthMachine.decoded M).cost ≤ 500000*UHF.cost I*S := by
    apply (Machine.cost_andThenLin_le_mul _ _).trans
    rw [hM]; gcongr
  have hf : (finish n N).cost ≤ 500000*S*S := by
    apply (Machine.cost_andThenLin_le_mul _ _).trans
    gcongr
  change (Carry.carry _ _ _ _).cost ≤ _
  apply (Carry.cost_carry_le _ _ _ _).trans
  change Carry.carryFactor _ _ _ * _ ≤ (250000000000*S*(500000*S*S)*(4*(32*N+32)+15921400))*(500000*UHF.cost I*S)
  unfold Carry.carryFactor Carry.onFirstFactor
  gcongr

end Foundations.HashOffsetImpl
