import Definitions.Def_Foundations_Impl_GenericThresholdSig
import Definitions.Def_Foundations_GlueP
import Definitions.Def_Foundations_HashSign_SignMachine

/-! # Partial signing by a single threshold server -/
namespace Foundations.GenericThresholdSig.SignTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM

def scale (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :=
  (ThresholdSig.paramsWord p).length + (Signature.paramsWord b).length + Signature.cost S + 1

def core (pw : Word) (B : ℕ) : Prog 42 := putW 4 pw ⨾ frmL 41 B [4,2,3]

theorem core_lf (pw : Word) (B : ℕ) : (core pw B).LoopFree :=
  ⟨loopFree_putW _ _,lf_frmL _ _ _⟩

theorem core_cf (pw : Word) (B : ℕ) : (core pw B).CoinFree := by
  have a := coinFree_putW (4 : Fin 42) pw
  have b := cf_frmL 41 B [4,2,3]
  simp only [Prog.CoinFree] at *
  simp [core,Prog.coinFreeB, *]

noncomputable def prep (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :=
  let B := 8 * scale p b S
  parseM [1,2,3] (core (Signature.paramsWord b) B) B B

noncomputable def signer (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :=
  (prep p b S).andThenLin (S.machine Signature.Alg.sign)

theorem run_signer (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (hdom : b.msgLens = p.msgLens) (k : Key) (hk : k ∈ (Signature.keyGen b S).support)
    (m : Word) (hm : ThresholdSig.IsMsg p m) :
    (signer p b S).run (encodeTuple [ThresholdSig.paramsWord p,k.2,m]) =
      (S.machine Signature.Alg.sign).run (encodeTuple [Signature.paramsWord b,k.2,m]) := by
  let B := 8 * scale p b S
  have hsk := (HashSignM.len_keys_le b S hk).2
  have hlen : m.length ∈ b.msgLens := hdom.symm ▸ hm
  have hm' := ElGamalM.le_length_encFinset hlen
  have hml : m.length ≤ (Signature.paramsWord b).length := by
    simp [Signature.paramsWord,GGM.length_encodeTuple']; omega
  have hk' : k.2.length ≤ Signature.cost S := by unfold Signature.cost; omega
  have hB : (ThresholdSig.paramsWord p).length + k.2.length + m.length + (Signature.paramsWord b).length < B := by
    unfold B scale; omega
  rw [signer,Machine.run_andThenLin]
  change ((parseM [1,2,3] (core (Signature.paramsWord b) B) B B).run _).bind _ = _
  rw [run_parseM _ (by unfold Reserved; decide) _ (core_lf ..) (core_cf ..) B B _ rfl
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
    (by simp [GGM.length_encodeTuple']; unfold B scale at *; omega),PMF.pure_bind]
  congr 1
  simp only [core,run_seq,run_putW]
  rw [run_frmL 41 B [4,2,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [ld,updApp] <;> omega)]
  simp [ld,updApp]

theorem width (b : Signature.Params) (S : Impl Signature.sig) (sk m w : Word)
    (hw : w ∈ (Signature.sign b S sk m).support) : w.length ≤ Signature.cost S := by
  have h := ElGamalR.length_out1_le S Signature.Alg.sign (Signature.paramsWord b) [sk,m] w hw
  unfold Signature.cost
  omega

theorem cost_signer (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :
    (signer p b S).cost ≤ (500000 * GGMHM.KM * 400^2) * (scale p b S)^3 := by
  let B := 8 * scale p b S
  let Q := core (Signature.paramsWord b) B
  have hp := cost_parseM_le [1,2,3] (core_lf (Signature.paramsWord b) B) B B
  have hpc : pcount Q ≤ (Signature.paramsWord b).length + 15*B + 12 := by
    simp [Q,core,pcount,pcount_putW,pcount_frmL]; omega
  have he : B + [1,2,3].length * (8*B+2) + pcount Q + 2 ≤ 400*scale p b S := by
    change B + 3 * (8*B+2) + pcount Q + 2 ≤ _
    unfold B scale at *; omega
  have hs : (S.machine Signature.Alg.sign).cost ≤ scale p b S := by
    unfold scale Signature.cost Machine.cost; omega
  calc
    _ ≤ 500000 * (prep p b S).cost * (S.machine Signature.Alg.sign).cost :=
      Machine.cost_andThenLin_le_mul _ _
    _ ≤ 500000 * (GGMHM.KM * (400 * scale p b S)^2) * scale p b S :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)))) hs
    _ = _ := by ring

end Foundations.GenericThresholdSig.SignTape
