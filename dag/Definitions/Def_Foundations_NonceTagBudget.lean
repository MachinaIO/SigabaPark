import Definitions.Def_Foundations_NonceTagMachine

/-! # Clock and description bounds for the nonce-based Carter–Wegman implementation -/
namespace Foundations.NonceTagBudget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM HashAuthTape HashAuthMachine
open NonceTagMachine (signer system params cap)

def stage (N : ℕ) := (KM + 6 * 3^42 * 65 * 241) * (1024*(N+1))^2

def verifierCost (N H : ℕ) :=
  (250000000000 * stage N * stage N * (4*(32*N+32)+15921400)) * (500000*H*stage N)

theorem verify_cost (p : NonceMAC.Params) (M : Machine) :
    let N := NonceTagVerifier.limit p M.time
    (NonceTagVerifier.verifier M (NonceMAC.paramsWord p) N).cost ≤ verifierCost N M.cost := by
  let a := NonceMAC.paramsWord p
  let N := NonceTagVerifier.limit p M.time
  have hn : N=8*(a.length+p.keyLen+p.msgLens.sup id+p.nonceLen+M.time+1)+8 := rfl
  have st (P : Prog 42) (lf : P.LoopFree) (l : ℕ) (h : l+pcount P+2 ≤ 1024*(N+1)) :
      (boundedM P l).cost ≤ stage N :=
    (cost_boundedM_le P lf l).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  have hp : (guarded (NonceTagVerifier.prepP a N) N (encodeTuple [[],sentinel M.time])).cost ≤ stage N := by
    apply st _ (guarded_shape _ (NonceTagVerifier.prep_shape ..).1 (NonceTagVerifier.prep_shape ..).2 ..).1
    simp [guardedP,NonceTagVerifier.prepP,pcount,pcount_putW,pcount_dropL,pcount_rdL,pcount_frmL,
      GGM.length_encodeTuple',sentinel];omega
  have hd : (boundedM (decodeP M.time) M.time).cost ≤ stage N := by
    apply st _ (lf_dec1P ..);simp [decodeP,pcount_dec1P];omega
  have hv : (boundedM (compareP N) (8*N+8)).cost ≤ stage N := by
    apply st _ (cmp_shape ..).1;simp [compareP,pcount,pcount_rdL,pcount_frmL];omega
  have de : (decoded M).cost ≤ 500000*M.cost*stage N := by
    apply (Machine.cost_andThenLin_le_mul _ _).trans;gcongr
  change (NonceTagVerifier.verifier M a N).cost ≤ _
  apply (Carry.cost_carry_le _ _ _ _).trans
  unfold Carry.carryFactor Carry.onFirstFactor verifierCost
  gcongr

def signCost (N X : ℕ) := 500000 * stage N * (CWM.KT * X^12)

theorem sign_cost (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig) :
    (signer p f h eps H F).cost ≤ signCost (cap p f h eps) (CWM.X p f h eps H F) := by
  let N := cap p f h eps
  have hn : N=8*((NonceMAC.paramsWord (params p f)).length+(CWM.pwH p f h eps).length+(CWM.pwF f).length+
    p.keyLen+(encFinset p.msgLens).length+f.inLen+h+1) := rfl
  have hp : (boundedM (NonceTagJobs.prepare (CWM.pwH p f h eps) (CWM.pwF f) h N) N).cost ≤ stage N := by
    apply (cost_boundedM_le _ (NonceTagJobs.flags ..).1 _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [NonceTagJobs.prepare,pcount,pcount_rdL,pcount_mvL,pcount_putW,pcount_frmL];omega
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (CWM.cost_tailM false)

theorem system_cost (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig) :
    let B := signCost (cap p f h eps) (CWM.X p f h eps H F)
    NonceMAC.cost (system p f h eps H F) ≤ B+verifierCost (NonceTagVerifier.limit (params p f) B) B := by
  let M := signer p f h eps H F
  let B := signCost (cap p f h eps) (CWM.X p f h eps H F)
  have hs : M.cost ≤ B := sign_cost ..
  have ht : M.time ≤ B := (Nat.le_add_right M.time M.descLen).trans hs
  have hl : NonceTagVerifier.limit (params p f) M.time ≤ NonceTagVerifier.limit (params p f) B := by
    unfold NonceTagVerifier.limit;omega
  have hv := verify_cost (params p f) M
  have eq : NonceMAC.cost (system p f h eps H F) = M.cost+
      (NonceTagVerifier.verifier M (NonceMAC.paramsWord (params p f)) (NonceTagVerifier.limit (params p f) M.time)).cost := by
    let V := NonceTagVerifier.verifier M (NonceMAC.paramsWord (params p f)) (NonceTagVerifier.limit (params p f) M.time)
    change M.time + V.time + (M.descLen + V.descLen) = (M.time+M.descLen)+(V.time+V.descLen)
    omega
  rw [eq]
  apply Nat.add_le_add hs
  apply hv.trans
  unfold verifierCost stage
  gcongr

end Foundations.NonceTagBudget
