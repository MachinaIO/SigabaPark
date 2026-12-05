import Definitions.Def_Foundations_Impl_RSAHashUnitCost
import Definitions.Def_Foundations_Impl_RSAHashSetupMachine
import Definitions.Def_Foundations_Impl_RSAHashCarry

namespace Foundations.RSAHashSetupMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSATDF RSATDF.MachCommon RSATDF.Gen NumberKit DHM

def primeBudget (l : ℕ) :=
  (3841 + tbC MRProg.main * 32^5 + MRProg.main.size)*(l+1)^10

def keyBudget (l W T : ℕ) :=
  let M := primeBudget l
  let I := RSAHashUnitMachine.invBudget W
  let Y := 200*(W+T+1)+6*(l*T)+M+I+94+50*l
  let S := 2*M+3*I+120*94+60*47+60*(6*((l-1)*T)+1)+120*T+60*(20*l+13*W)+27005
  40000*Y^3+6*S*3^133*(4+4*133+S)

theorem key_cost (rp : RSA.Params) (bs : Finset ℕ) (T : ℕ) (fb : ℕ×ℕ)
    (ha : RSA.Admissible rp) (hc : bs.card≤3*rp.primeBits) :
    ((cfg rp bs).mach rp.primeBits (dWidth rp) T (toBits (dWidth rp) rp.e) fb).cost ≤
      keyBudget rp.primeBits (dWidth rp) T := by
  let c := cfg rp bs
  let l := rp.primeBits
  let W := dWidth rp
  let ew := toBits W rp.e
  obtain ⟨hl,hlw,he⟩ := width_facts rp ha
  have hw : ew.length=W := length_toBits _ _
  have ht := c.time_le_Y (ℓ:=l) (W:=W) (T:=T) ew fb (by dsimp [l]; omega)
    (by dsimp [l,W]; omega) hw (c.yok_Ydef _ _ _ _ _)
  have hy := c.Ydef_le (ℓ:=l) (T:=T) ew fb hw
  have hs := c.size_gProg l W T ew fb
  rw [hw,pc_eq] at hs
  have hm : timeBound c.P l + lenBound c.P l + c.P.size ≤ primeBudget l :=
    MRProg.bounds_primeProg _ _ (by simpa [l] using hc)
  have hi : timeBound c.Q W + lenBound c.Q W + c.Q.size ≤ RSAHashUnitMachine.invBudget W :=
    InvModP.bounds_invProg _
  have hp : c.kP=47 := rfl
  have hq : c.kQ=47 := rfl
  have y : c.Ydef l W T ew fb ≤ 200*(W+T+1)+6*(l*T)+primeBudget l+
      RSAHashUnitMachine.invBudget W+94+50*l := by omega
  have s : (c.gProg l W T ew fb).size+5 ≤ 2*primeBudget l+3*RSAHashUnitMachine.invBudget W+
      120*94+60*47+60*(6*((l-1)*T)+1)+120*T+60*(20*l+13*W)+27005 := by omega
  have hd : (c.mach l W T ew fb).descLen ≤ _ := descLen_le _ _ _
  change _ ≤ 6*((c.gProg l W T ew fb).size+5)*3^133*(4+4*133+((c.gProg l W T ew fb).size+5)) at hd
  apply Nat.add_le_add
  · exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left y _))
  · apply hd.trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s)) (Nat.add_le_add_left s _)

def budget (rp : RSA.Params) (T : ℕ) :=
  let w := 2*rp.primeBits
  500000*keyBudget rp.primeBits (dWidth rp) T *
    (250000000000*NaorCommitment.Tapes.compiledBound (2*w) (8*w+7)*
      NaorCommitment.Tapes.compiledBound (4*w+2) (10*w+4)*Carry.onFirstFactor (4*w+2)*
      RSAHashUnitMachine.budget w T)

theorem cost (rp : RSA.Params) (bs : Finset ℕ) (T : ℕ) (fb : ℕ×ℕ)
    (ha : RSA.Admissible rp) (hc : bs.card≤3*rp.primeBits) :
    (machine rp bs T fb).cost ≤ budget rp T := by
  let w := 2*rp.primeBits
  have h₁ := NaorCommitment.Tapes.compile_cost (dupP w)
    (show (dupP w).LoopFree from ⟨trivial,lf_moveN' _ _ _,lf_moveN' _ _ _⟩) (2*w)
  have h₂ := NaorCommitment.Tapes.compile_cost (joinP w)
    (show (joinP w).LoopFree from ⟨lf_unframeN _ _ _,lf_moveN' _ _ _,lf_frameMoveN _ _ _,trivial⟩) (4*w+2)
  rw [show pcount (dupP w)=8*w+7 by simp [dupP,cp,pcount,pcount_moveN']; omega] at h₁
  rw [show pcount (joinP w)=10*w+4 by simp [joinP,pcount,pcount_moveN',pcount_unframeN,pcount_frameMoveN]; omega] at h₂
  obtain ⟨hl,-⟩ := width_facts rp ha
  have hu := RSAHashUnitMachine.cost w T (by dsimp [w]; omega)
  unfold machine budget
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (key_cost rp bs T fb ha hc))
  apply (Carry.cost_carry_le ..).trans
  unfold Carry.carryFactor
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) h₂)) hu

end Foundations.RSAHashSetupMachine
