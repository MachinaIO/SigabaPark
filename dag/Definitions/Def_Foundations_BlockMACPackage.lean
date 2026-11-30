import Definitions.Def_Foundations_HashAuthCost
import Definitions.Def_Foundations_PRFMAC_TapeRed

/-! # A serialized signer and verifier around a deterministic keyed tag evaluator -/
namespace Foundations.BlockMACPackage
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM HashAuthTape
open HashAuthMachine (limit sentinel signer verifier decoded run_verifier stageCost totalCost decodeP)
noncomputable def impl (p : MAC.Params) (b : Word) (M : Machine) (hd : M.Deterministic) : Impl MAC.sig :=
  let a := MAC.paramsWord p
  let N := limit a b p.keyLen (p.msgLens.sup id) M.time
  { machine := fun i => if i = MAC.Alg.sign then signer M a b N else verifier M b N
    deterministic := by
      intro i hi
      split
      next he => subst i; contradiction
      next =>
        exact Carry.deterministic_carry _ _ _ _
          (deterministic_boundedM _ (guarded_shape _ (prep_shape ..).1 (prep_shape ..).2 ..).2 _)
          (Carry.deterministic_andThenLin _ _ hd
            (deterministic_boundedM _ (cf_dec1P ..) _))
          (deterministic_boundedM _ (cmp_shape ..).2 _) }

theorem laws (p : MAC.Params) (b : Word) (M : Machine) (hd : M.Deterministic)
    (k m : Word) (hk : k.length = p.keyLen) (hm : MAC.IsMsg p m) :
    MAC.sign p (impl p b M hd) k m = ((M.run (encodeTuple [b,k,m])).map StreamCipher.dec1) ∧
    ∀ t, MAC.accepts p (impl p b M hd) k m t =
      (((M.run (encodeTuple [b,k,m])).map StreamCipher.dec1)).map fun u => decide (u=t) := by
  let a := MAC.paramsWord p
  let N := limit a b p.keyLen (p.msgLens.sup id) M.time
  have hml : m.length ≤ p.msgLens.sup id := Finset.le_sup (f := id) hm
  have hN : N = 8*(a.length+b.length+p.keyLen+p.msgLens.sup id+M.time+1)+8 := rfl
  constructor
  · unfold MAC.sign
    rw [Glue.out1_eq_map _ _ rfl]
    change ((signer M a b N).run (encodeTuple [a,k,m])).map _ = _
    have h3 : (encodeTuple [a,k,m]).length ≤ N := by simp [GGM.length_encodeTuple']; omega
    have h2 : (encodeTuple [k,m]).length ≤ N := by simp [GGM.length_encodeTuple']; omega
    rw [signer,Machine.run_andThenLin,run_boundedM _ (sign_shape ..).1 (sign_shape ..).2,
      List.take_of_length_le (by omega),sign_out _ _ _ _ _ h2,PMF.pure_bind]
  · intro t
    unfold MAC.accepts MAC.verify
    rw [Glue.out1_eq_map _ _ rfl]
    change (((verifier M b N).run (encodeTuple [a,k,m,t])).map _).map _ = _
    rw [run_verifier _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro ht; simp [GGM.length_encodeTuple']; omega)]
    simp only [PMF.map_comp]
    apply congrArg (fun f => (M.run (encodeTuple [b,k,m])).map f)
    funext w
    simp [Function.comp_def,PRFMAC.dec1_encodeTuple_single,MAC.Accepts]

theorem cost_le (p : MAC.Params) (b : Word) (M : Machine) (hd : M.Deterministic) :
    MAC.cost (impl p b M hd) ≤ totalCost
      (limit (MAC.paramsWord p) b
        p.keyLen (p.msgLens.sup id) M.time) M.cost := by
  let a := MAC.paramsWord p
  let N := limit a b p.keyLen (p.msgLens.sup id) M.time
  have hN : N = 8*(a.length+b.length+p.keyLen+p.msgLens.sup id+M.time+1)+8 := rfl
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
  have decoderBound : (boundedM (decodeP M.time) M.time).cost ≤ stageCost N := by
    apply stage _ (lf_dec1P ..)
    simp [decodeP,pcount_dec1P]; omega
  have hv : (boundedM (compareP N) (8*N+8)).cost ≤ stageCost N := by
    apply stage _ (cmp_shape ..).1
    simp [compareP,pcount,pcount_rdL,pcount_frmL]; omega
  have hS : (signer M a b N).cost ≤ 500000*stageCost N*M.cost := by
    apply (Machine.cost_andThenLin_le_mul _ _).trans
    gcongr
  have hD : (decoded M).cost ≤ 500000*M.cost*stageCost N := by
    apply (Machine.cost_andThenLin_le_mul _ _).trans
    gcongr
  have hV : (verifier M b N).cost ≤
      (250000000000*stageCost N*stageCost N*(4*(32*N+32)+15921400))*(500000*M.cost*stageCost N) := by
    apply (Carry.cost_carry_le _ _ _ _).trans
    unfold Carry.carryFactor Carry.onFirstFactor
    gcongr
  have eq : MAC.cost (impl p b M hd) = (signer M a b N).cost + (verifier M b N).cost := by
    change (signer M a b N).time + (verifier M b N).time +
      ((signer M a b N).descLen + (verifier M b N).descLen) = _
    unfold Machine.cost; omega
  rw [eq]
  exact Nat.add_le_add hS hV

end Foundations.BlockMACPackage
