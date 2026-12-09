import Definitions.Def_Foundations_HashAuthMachine

/-! # Uniform cost of both algorithms of the one-time hash MAC (Theorem 7.12)

The common stage bound charges the length of the inputs, the program description,
and all branch code. The verifier uses carry composition across one decoded hash call.
-/
namespace Foundations.HashAuthMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM HashAuthTape

def stageCost (N : ℕ) := (KM + 6 * 3^42 * 65 * 241) * (256*(N+1))^2

def totalCost (N H : ℕ) :=
  let S := stageCost N
  500000*S*H + (250000000000*S*S*(4*(32*N+32)+15921400))*(500000*H*S)

theorem cost_le (bits : ℕ) (p : UHF.BoundParams) (I : Impl UHF.sig) :
    MAC.cost (impl bits p I) ≤ totalCost
      (limit (MAC.paramsWord (params bits p)) (UHF.boundParamsWord p)
        p.keyLen (p.msgLens.sup id) (I.machine UHF.Alg.hash).time) (UHF.cost I) := by
  let M := I.machine UHF.Alg.hash
  let a := MAC.paramsWord (params bits p)
  let b := UHF.boundParamsWord p
  let N := limit a b p.keyLen (p.msgLens.sup id) M.time
  have hN : N = 8*(a.length+b.length+p.keyLen+p.msgLens.sup id+M.time+1)+8 := rfl
  have hM : M.cost = UHF.cost I := rfl
  have stage (P : Prog 42) (h : P.LoopFree) (l : ℕ) (hl : l+pcount P+2 ≤ 256*(N+1)) :
      (boundedM P l).cost ≤ stageCost N :=
    (cost_boundedM_le P h l).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
  have hs : (boundedM (signP a b N) N).cost ≤ stageCost N := by
    apply stage _ (sign_shape ..).1
    simp [signP,pcount,pcount_dropL,pcount_putW,pcount_mvL,Prog.length_frame]; omega
  have hp : (guarded (prepP b N) N (encodeTuple [[],sentinel M.time])).cost ≤ stageCost N := by
    apply stage _ (guarded_shape _ (prep_shape ..).1 (prep_shape ..).2 ..).1
    simp [guardedP,prepP,pcount,pcount_putW,pcount_dropL,pcount_rdL,pcount_frmL,
      GGM.length_encodeTuple',sentinel]
    omega
  have hd : (boundedM (decodeP M.time) M.time).cost ≤ stageCost N := by
    apply stage _ (lf_dec1P ..)
    simp [decodeP,pcount_dec1P]; omega
  have hv : (boundedM (compareP N) (8*N+8)).cost ≤ stageCost N := by
    apply stage _ (cmp_shape ..).1
    simp [compareP,pcount,pcount_rdL,pcount_frmL]; omega
  have hS : (signer M a b N).cost ≤ 500000*stageCost N*UHF.cost I := by
    apply (Machine.cost_andThenLin_le_mul _ _).trans
    rw [hM]; gcongr
  have hD : (decoded M).cost ≤ 500000*UHF.cost I*stageCost N := by
    apply (Machine.cost_andThenLin_le_mul _ _).trans
    rw [hM]; gcongr
  have hV : (verifier M b N).cost ≤
      (250000000000*stageCost N*stageCost N*(4*(32*N+32)+15921400))*(500000*UHF.cost I*stageCost N) := by
    apply (Carry.cost_carry_le _ _ _ _).trans
    unfold Carry.carryFactor Carry.onFirstFactor
    gcongr
  have eq : MAC.cost (impl bits p I) = (signer M a b N).cost + (verifier M b N).cost := by
    change (signer M a b N).time + (verifier M b N).time +
      ((signer M a b N).descLen + (verifier M b N).descLen) = _
    unfold Machine.cost; omega
  rw [eq]
  exact Nat.add_le_add hS hV

end Foundations.HashAuthMachine
