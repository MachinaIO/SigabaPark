import Definitions.Def_Foundations_RSAFDHSigningCall

/-! # Parameter-uniform costs for fixed-key RSA-FDH signing
The same polynomial bounds both machines, including the PRF subroutine,
private key fields, the full modular power, the ordinary ROM submission
and the postprocessing of the signature. -/
namespace Foundations.RSAFDHSigningCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM MerkleBounds GlueP GGMHM ElGamalM
open RSAFDHSaltMachine RSAFDHSigningCall FDHSingleCall
structure Input where
  p : PRF.Params
  i : SigabaNeo.Impl PRF.sig
  k : Word
  w : ℕ
  L : ℕ
  E : ℕ
  n : ℕ
  d : ℕ
def size (x : Input) := x.p.inLen+(PRF.paramsWord x.p).length+(x.i.machine PRF.Alg.eval).cost+x.k.length+x.w+x.L+x.E
abbrev Cert := Poly size
theorem requestCost (p : PRF.Params) (i : SigabaNeo.Impl PRF.sig) (k : Word) (T : ℕ) :
    let M := i.machine PRF.Alg.eval
    let B := T+(PRF.paramsWord p).length+k.length
    let D := B+M.time
    let H := KM+6*3^42*65*241
    (request p i k T).cost≤250000000000*(H*(500*(B+1))^2)*(KM*(500*(D+1))^2)*
      (4*(24*B+12)+15921400)*(500000*M.cost*(H*(14*M.time+11)^2)) := by
  dsimp only
  let M := i.machine PRF.Alg.eval
  let B := T+(PRF.paramsWord p).length+k.length
  let D := B+M.time
  have front : (boundedM (load (PRF.paramsWord p) k B) B).cost≤(KM+6*3^42*65*241)*(500*(B+1))^2 := by
    apply (cost_boundedM_le _ (loadFlags ..).1 _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [load,pcount,pcount_putW,pcount_frmL];dsimp [B];omega
  have fin : (FDHImageProcessor.parser (pack D) D).cost≤KM*(500*(D+1))^2 := by
    apply (cost_parseM_le _ (packFlags ..).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [pack,pcount,pcount_frmL];omega
  have mid : (HashAuthMachine.decoded M).cost≤500000*M.cost*((KM+6*3^42*65*241)*(14*M.time+11)^2) := by
    apply (Machine.cost_andThenLin_le_mul ..).trans;apply Nat.mul_le_mul_left
    apply (cost_boundedM_le _ (lf_dec1P ..) _).trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    rw [pcount_dec1P];omega
  apply (Carry.cost_carry_le ..).trans
  unfold Carry.carryFactor Carry.onFirstFactor
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ front) fin)) mid

theorem uniform : ∃ K d : ℕ,∀ x : Input,
    (ordinary x.p.inLen x.w x.L x.E x.n x.d).cost+(salted x.p x.i x.k x.w x.L x.E x.n x.d).cost≤K*(size x+1)^d := by
  change Cert _
  have a : Cert (fun x => x.p.inLen) := linear (by intro x;unfold size;omega)
  have pw : Cert (fun x => (PRF.paramsWord x.p).length) := linear (by intro x;unfold size;omega)
  have k : Cert (fun x => x.k.length) := linear (by intro x;unfold size;omega)
  have m : Cert (fun x => (x.i.machine PRF.Alg.eval).cost) := linear (by intro x;unfold size;omega)
  have mt := m.of_le (fun x => (x.i.machine PRF.Alg.eval).time_le_cost)
  have w : Cert Input.w := linear (by intro x;unfold size;omega)
  have L : Cert Input.L := linear (by intro x;unfold size;omega)
  have E : Cert Input.E := linear (by intro x;unfold size;omega)
  have root : Cert (fun x => (RSAFDHRootMachine.machine x.L x.E x.n x.d).cost) := by
    apply Poly.of_le _ (fun x : Input => RSAFDHRootMachine.cost x.L x.E x.n x.d)
    unfold RSAFDHRootMachine.budget
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have rt := root.of_le (fun x => (RSAFDHRootMachine.machine x.L x.E x.n x.d).time_le_cost)
  have rawC : Cert (fun x => (raw x.L x.E x.n x.d).cost) := by
    apply GenericThresholdSig.KeyGenTape.seqCost root
    apply Poly.of_le _ (fun x : Input => cost_boundedM_le _ (lf_dec1P ..) _)
    simp only [pcount_dec1P]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have ordinaryC : Cert (fun x => (ordinaryEnd x.L x.E x.n x.d x.w).cost) := by
    apply GenericThresholdSig.KeyGenTape.seqCost _ rawC
    apply Poly.of_le _ (fun x : Input => ROMKDF.SlotTape.cost (2*x.w+2) 0)
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have saltedC : Cert (fun x => (saltedEnd x.L x.E x.n x.d x.w).cost) := by
    apply GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdDec.UniformCost.carry rawC ((((MerkleBounds.const 2).mul w).add (MerkleBounds.const 4))))
    apply Poly.of_le _ (fun x : Input => cost_parseM_le _ (lf_frmL ..) _ _)
    simp only [pcount_frmL,List.length_cons,List.length_nil]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have initCost (W : ℕ) : Cert (fun x => (initial x.p.inLen x.w W).cost) := by
    have ident := ((const KM).mul ((a.add (const 2)).pow 2)).of_le (fun x => cost_idM_le x.p.inLen)
    have it := ident.of_le (fun x => (idM x.p.inLen).time_le_cost)
    have clock := (((const 2).mul ((it.add (const 2)).pow 2)).mul ident).of_le (fun x => ThresholdOracleClock.cost (idM x.p.inLen))
    apply Poly.of_le _ (fun x : Input => OutQ.cost_outQuery_le _ _)
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have driverCost (W : ℕ) (P : Input → Machine) (pc : Cert (fun x => (P x).cost)) :
      Cert (fun x => (SaltedSignatureReducer.driver (initial x.p.inLen x.w W) (P x)).cost) := by
    have ini := initCost W
    have tm := ini.of_le (fun x => (show (initial x.p.inLen x.w W).time ≤ (initial x.p.inLen x.w W).cost by unfold Machine.cost;omega))
    have clock := (((const 2).mul ((tm.add (const 2)).pow 2)).mul ini).of_le (fun x => ThresholdOracleClock.cost (initial x.p.inLen x.w W))
    have pt := pc.of_le (fun x => (P x).time_le_cost)
    apply Poly.of_le _ (fun x : Input => OutQ.cost_outQuery_le _ _)
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have hor (W : ℕ) (P : Input → Machine) (pc : Cert (fun x => (P x).cost)) :
      Cert (fun x => horizon x.p.inLen x.w W (P x)) :=
    (driverCost W P pc).of_le (fun x => by unfold horizon Machine.cost;omega)
  have scalar (W : ℕ) (M P : Input → Machine) (mc : Cert (fun x => (M x).cost)) (pc : Cert (fun x => (P x).cost)) :
      Cert (fun x => (FDHSingleCall.machine x.p.inLen x.w W [x.p.inLen] (M x) (P x)).cost) := by
    have dc := driverCost W P pc
    have dt := hor W P pc
    unfold horizon at dt
    change Cert (fun x => (SaltedSignatureReducer.machine _ _ _ _ _).cost)
    apply Poly.of_le _ (fun x : Input => SaltedReducerCost.aggregate (initial x.p.inLen x.w W) (M x) (P x) [x.p.inLen] x.w)
    unfold SaltedReducerCost.scale SaltedReducerCost.tapeCharge SaltedReducerCost.paddedCharge
      SaltedHandlerCost.states SaltedHandlerCost.count SaltedHandlerCost.clock
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  apply Poly.add
  · apply scalar 0 _ _ _ ordinaryC
    have t := hor 0 _ ordinaryC
    apply Poly.of_le _ (fun x : Input => cost_boundedM_le _ (lf_frmL ..) _)
    simp only [pcount_frmL,List.length_cons,List.length_nil]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  · apply scalar 1 _ _ _ saltedC
    have t := hor 1 _ saltedC
    apply Poly.of_le _ (fun x : Input => requestCost x.p x.i x.k _)
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
end Foundations.RSAFDHSigningCost
