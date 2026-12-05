import Definitions.Def_Foundations_CBCEncodedSecurity
import Definitions.Def_Foundations_ECBCCallerPackage

/-! # Native CBC-MAC signer and verifier for a supplied prefix-free tape encoder -/
namespace Foundations.CBCEncodedMAC
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Crypto Turing GlueP ElGamalM GGMHM
open PrefixCBCExpansion (Block)
open CBCEncodedInputs (request wire)
abbrev W := List Bool
def cap (p : Cipher.Params) (c : BlockCipher.Params) (m L : ℕ) := (Cipher.paramsWord p).length+c.keyLen+m+c.blockLen*L+1
noncomputable def route (b : W) (B : ℕ) (M : Machine) :=
  Carry.carry (parseM [1,2,3] (frmL 41 B [3,2]) (B+1) (8*B+8)) M
    (parseM [1,2] (ECBCCallerStages.outer b B) (B+1) (8*B+8)) (8*B+8)
noncomputable def machine (p : Cipher.Params) (c : BlockCipher.Params) (m L : ℕ) (M G : Machine) :=
  (route (Cipher.paramsWord p) (cap p c m L) M).andThenLin (CBCTagMachine.machine p c L G)
theorem det (p : Cipher.Params) (c : BlockCipher.Params) (m L : ℕ) (M G : Machine)
    (md : M.Deterministic) (gd : G.Deterministic) : (machine p c m L M G).Deterministic := by
  apply Carry.deterministic_andThenLin
  · exact Carry.deterministic_carry _ _ _ _ (LamportEntryU.det_parse _ _ _ _ (cf_frmL ..)) md
      (LamportEntryU.det_parse _ _ _ _ (ECBCCallerStages.flags_outer ..).2)
  · exact CBCFixedForgery.det p c L G gd

theorem routed (b k q y : W) (B : ℕ) (M : Machine) (hb : b.length≤B) (hk : k.length≤B)
    (hq : q.length≤B) (hy : y.length≤B) (enc : M.run q=PMF.pure y) :
    (route b B M).run (encodeTuple [b,k,q])=PMF.pure (encodeTuple [b,k,y]) := by
  have get : (parseM [1,2,3] (frmL 41 B [3,2]) (B+1) (8*B+8)).run (encodeTuple [b,k,q])=PMF.pure (encodeTuple [q,k]) := by
    rw [run_parseM _ (by unfold Reserved;decide) _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
      (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
    rw [run_frmL 41 B [3,2] _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp] <;> omega)]
    simp [ld,updApp]
  rw [route,Carry.run_carry_tuple _ _ _ _ _ _ _ get (by simp [GGM.length_encodeTuple'];omega),enc,PMF.pure_bind]
  rw [run_parseM _ (by unfold Reserved;decide) _ (ECBCCallerStages.flags_outer ..).1 (ECBCCallerStages.flags_outer ..).2
    _ _ _ rfl (by intro z hz;simp at hz;rcases hz with rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
  exact congrArg PMF.pure (ECBCCallerStages.outer_run _ _ _ _ hb hy hk)

theorem law (p : Cipher.Params) (c : BlockCipher.Params) (m L : ℕ) (M G : Machine)
    (hn : 0<c.blockLen) (e : Block m ↪ CBCInput c.blockLen L) (k q : W) (hk : k.length=c.keyLen) (hq : q.length=m)
    (enc : M.run q=PMF.pure (request e q)) (g : Block c.blockLen → Block c.blockLen)
    (base : ∀ z : W,z.length=c.blockLen → G.run (encodeTuple [CBCI.pwB c,k,z])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw g z))) :
    (machine p c m L M G).run (encodeTuple [Cipher.paramsWord p,k,q])=
      PMF.pure (encodeTuple [PRF.funWord (cbcMacFinite g (e (PRF.wordFun m q)))]) := by
  let a := e (PRF.wordFun m q)
  have he : M.run q=PMF.pure (wire a) := by simpa [request,hq,a] using enc
  have bound : (wire a).length≤c.blockLen*L := (CBCEncodedInputs.width a).le.trans (Nat.mul_le_mul_left _ a.1.isLt)
  rw [machine,Machine.run_andThenLin,routed _ _ _ _ _ _ (by unfold cap;omega) (by unfold cap;omega)
    (by unfold cap;omega) (by unfold cap;omega) he,PMF.pure_bind]
  let xs := (cbcInputBlocks a).map PRF.funWord
  have h := CBCTagMachine.law p c L G k hk hn (CBCFixedInputs.raw g) (fun z hz => ⟨base z hz,PRF.funWord_length _⟩)
    xs (by intro z hz;obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz;exact PRF.funWord_length _) (by
      change ((cbcInputBlocks a).map PRF.funWord).length≤L
      rw [List.length_map,length_cbcInputBlocks];exact a.1.isLt)
  have zero : PRF.funWord (0:Block c.blockLen)=List.replicate c.blockLen false := by
    apply List.ext_getElem <;> simp [PRF.funWord] <;> intros <;> rfl
  rw [←zero] at h
  have dig : CBCTagTape.digest (CBCFixedInputs.raw g) (PRF.funWord 0) xs=PRF.funWord (cbcMacFinite g a) := CBCKeyedBlocks.digest c.blockLen g 0 (cbcInputBlocks a)
  rw [dig] at h
  exact h
end Foundations.CBCEncodedMAC
