import Definitions.Def_Foundations_RSAFDHIntervalVerify
import Definitions.Def_Foundations_RSAFDHIntervalBudget
/-! # Full native key, signing and verification methods in the interval ROM game
Conditioning on a generated prime pair leaves an independent complementary hash
table, the forger's private tape and uniform digest values at signing addresses. -/
namespace Foundations.RSAFDHIntervalGame
open Classical SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM RSATDF RSATDF.MachCommon
open FDHGeneratedKeyGame FDHAdaptiveTableSplit RSAFDHAdaptiveAddresses RSAFDHMachineGame FDHSignatureExperiment
noncomputable def impl (c : Gen.Cfg) (tp : TDF.Params) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ)
    (p : Signature.Params) (h : ROM.Params) (m : ℕ) : ROMSignature.Implementation where
  machine a := if a=Signature.Alg.keyGen then RSAFDHIntervalKeys.machine c rp T fb else if a=Signature.Alg.sign then
    RSAFDHIntervalSign.machine tp rp p m h.outLen else RSAFDHIntervalVerify.machine
      (RSAFDHIntervalVerify.size p (2*rp.primeBits) h.outLen m) rp.e
  deterministic a hh := by
    split
    next yes => subst a;contradiction
    next no =>
      split
      next yes => subst a;contradiction
      next => exact FDHSingleQueryPin.det _
theorem fixed (c : Gen.Cfg) (tp : TDF.Params) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ)
    (p : Signature.Params) (h : ROM.Params) (m : ℕ) (A : Machine 2)
    (ha : RSA.Admissible rp) (spec : c.Spec rp.primeBits (dWidth rp)) (room : m≤h.maxInput)
    (lens : p.msgLens={m}) (P Q : ℕ) [NeZero (P*Q)] (pq : (P,Q)∈RSA.primePairs rp.primeBits rp.e)
    (hb : 2^h.outLen<P*Q) (perm : Function.Bijective (fun x : ZMod (P*Q) => x^rp.e)) :
    let i := impl c tp rp T fb p h m
    let k := RSAFDHIntervalKeys.keyPair c rp (P,Q)
    (RSAFDHIntervalKeys.game h p i none A k).map (fun z => decide (Signature.Wins p z)) =
      (Probability.PMF.pi (fun _ : {a : Row (h:=h) // ¬atWidth m a} => Probability.PMF.uniformOfFintype (Cell (h:=h)))).bind
      fun outside => (uniformWord A.time).bind fun coins =>
      (Probability.PMF.pi (fun _ : Msg m => Probability.PMF.uniformOfFintype (Cell (h:=h)))).map
        fun ys => (RSAFDHWordDriver.forge h.outLen rp.e hb perm
          (FDHMachineStrategy.strategy (plain (n:=P*Q) m h.outLen (2*rp.primeBits) (spare m outside)) A
            (encodeTuple [Signature.paramsWord p,k.1]) coins) (A.time+1) ys).isSome := by
  classical
  intro i k
  rw [RSAFDHIntervalKeys.game,splitLaw (atWidth m),PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext outside
  rw [PMF.map_bind,←independent m room]
  simp only [PMF.map_comp]
  conv_rhs => simp only [←PMF.bind_pure_comp]; rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext inside
  change _=(uniformWord A.time).bind (PMF.pure ∘ (fun coins =>
    (RSAFDHWordDriver.forge h.outLen rp.e hb perm
      (FDHMachineStrategy.strategy (plain (n:=P*Q) m h.outLen (2*rp.primeBits) (spare m outside)) A
        (encodeTuple [Signature.paramsWord p,k.1]) coins) (A.time+1) (fun j => inside (slice m room j))).isSome))
  rw [PMF.bind_pure_comp]
  apply RSAFDHAdaptiveForgery.ordinary _ _ _ _ _ _ _ m h.outLen (2*rp.primeBits) rp.e
    (by have := ha.2.2.1;omega) hb perm (spare m outside) _
  · intro x
    change (x.length∈p.msgLens) ↔ (RSAFDHMachineGame.read m x).isSome
    by_cases eq : x.length=m <;> simp [lens,RSAFDHMachineGame.read,eq]
  · exact publicRead m _ room inside outside
  · exact RSAFDHIntervalMethods.signing c rp ha spec P Q pq tp h p m room hb perm i rfl inside outside
  · intro msg sg
    have hv := RSAFDHIntervalVerify.eager (n:=P*Q) p h (2*rp.primeBits) m rp.e room
      (MachAssembly.primePairs_facts pq).2.2.2.2 hb i rfl inside outside msg sg
    simpa only [k,RSAFDHIntervalKeys.keyPair,natWord_eq_toBits,plain] using hv
end Foundations.RSAFDHIntervalGame
