import Definitions.Def_Foundations_AdaptiveOTSessions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler
import SigabaNeoStd.Machines.Inline.OfPTMOps

/-! Section 11.6.4's malicious-sender random-key branch. For each ciphertext
chosen independently of the replacement key, the zero-query integrity forger
writes that ciphertext. Its exact machine cost gives the concrete failure
bound, uniform in the key length and ciphertext contents. -/
namespace Foundations.AdaptiveOTSessions
open SigabaNeo Cslib Turing MultiTapeTM.Internal.NativeCompiler
noncomputable def forger (c : W) : Machine 1 :=
  Machine.ofPTMOps (MultiTapePTM.ofDeterministic (constantOutputTM c)) (c.length+1)
def forgeryCost (n : ℕ) := n+1 + 6*(n+1)*3*(9+Nat.size (n+1))

theorem forge_cost (c : W) : (forger c).cost = forgeryCost c.length := by
  simp [forger,Machine.ofPTMOps,Machine.cost,Machine.descLen,Machine.entryBits,forgeryCost]

theorem forge_run (c x : W) {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (s : σ) :
    (forger c).runWith O x s = PMF.pure (c,s) := by
  rw [forger,Machine.runWith_ofPTMOps,MultiTapePTM.run_interpret_runOracle_ofDeterministic]
  have h := (MultiTapeTM.computesTidily_iff_runFrom.mp (computesTidily_constantOutputTM x c)).1
  rw [MultiTapeTM.initCfg_eq_wordsCfg, h]
  rfl

noncomputable def wrongKey (p : Cipher.Params) (I : Impl AE.sig) (c : W) :=
  (uniformWord p.keyLen).bind fun k => (AE.dec p I k c).map fun d => decide (AE.AcceptsMsg p d)

theorem wrong_key_bits (p : Cipher.Params) (I : Impl AE.sig) (hi : AE.CISecure p I) (c : W) :
    (2:ℝ)^p.secBits * prob (wrongKey p I c) (· = true) ≤ forgeryCost c.length := by
  have h := hi (forger c)
  rw [WinBits,forge_cost] at h
  exact (show AE.ciExp p I (forger c) = wrongKey p I c by
    simp [AE.ciExp,wrongKey,forge_run,PMF.pure_bind]) ▸ h

end Foundations.AdaptiveOTSessions
