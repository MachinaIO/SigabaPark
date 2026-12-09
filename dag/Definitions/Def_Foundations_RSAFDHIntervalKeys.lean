import Definitions.Def_Foundations_RSAFDHGeneratedBound
import Definitions.Def_Foundations_RSATDF_GenMach
import Definitions.Def_Foundations_ReceiverDHReduction

/-! # The native RSA key generator in the adaptive FDH interval game
The experiment draws both primes using the compiled bounded rejection sampler.
The same pair drives the public modulus, the trapdoor and the entire adaptive
forgery. Replacing this law by the RSA assumption's key law costs only the
two prime-sampling failure probabilities. -/
namespace Foundations.RSAFDHIntervalKeys
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM FDHWholeOracle FDHSignatureExperiment FDHGeneratedKeyGame
open RSATDF RSATDF.MachCommon
noncomputable def keyPair (c : Gen.Cfg) (rp : RSA.Params) (pq : ℕ × ℕ) : Word × Word :=
  (RSA.natWord (2*rp.primeBits) (pq.1*pq.2),skWord rp (pq.1*pq.2) (c.dOf (dWidth rp) rp.e pq))
noncomputable def machine (c : Gen.Cfg) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) :=
  ReceiverDHReduction.machine (c.mach rp.primeBits (dWidth rp) T (toBits (dWidth rp) rp.e) fb)
noncomputable def O (h : ROM.Params) (f : Values h) (q : Fin 1 × Word) : StateT Unit PMF Word :=
  fun u => PMF.pure (read h f (false,q.2),u)
private theorem lift {α : Type} (h : ROM.Params) (f : Values h) (C : Client α) :
    eval h f C=(ProbOracleComp.runWith (fun q => StateT.lift (PMF.pure (read h f q))) C ()).map Prod.fst := by
  rw [ProbOracleComp.runWith_lift,PMF.map_comp]
  exact (PMF.map_id _).symm
theorem primitive (h : ROM.Params) (f : Values h) (i : ROMSignature.Implementation) (p : Signature.Params)
    (a : Signature.Alg) (args : List Word) :
    eval h f (FDHSignatureExperiment.primitive i a p args) =
      ((i.machine a).runWith (O h f) (encodeTuple (Signature.paramsWord p::args)) ()).map
        (fun z => decodeTuple (Signature.sig a).outputs.length z.1) := by
  rw [lift,FDHSignatureExperiment.primitive,ProbOracleComp.runWith_map,ProbOracleComp.runWith_simulate,PMF.map_comp]
  have one (q : Fin 1 × Word) :
      ProbOracleComp.runWith (fun q => StateT.lift (PMF.pure (read h f q))) (ProbOracleComp.query (false,q.2))=O h f q := by
    funext u;rw [ProbOracleComp.runWith_query];simp [O,StateT.lift]
  simp_rw [one];rfl
theorem generated (c : Gen.Cfg) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) (ha : RSA.Admissible rp)
    (spec : c.Spec rp.primeBits (dWidth rp)) (ok : fb∈RSA.primePairs rp.primeBits rp.e)
    (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (installed : i.machine Signature.Alg.keyGen = machine c rp T fb) (f : Values h) :
    eval h f (keys i p)=(pairSampler rp T fb).map (keyPair c rp) := by
  unfold keys eval
  rw [OracleComp.interpret_bind]
  change (eval h f (FDHSignatureExperiment.primitive i Signature.Alg.keyGen p [])).bind _=_
  rw [primitive,installed,machine,ReceiverDHReduction.machine_law,LamportR.runWith_closed,c.run_mach rp T fb ha spec ok,PMF.bind_map,PMF.bind_map,PMF.bind_map,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext pq
  simp only [Function.comp_apply,OracleComp.interpret_pure]
  change PMF.pure ((decodeTuple 2 (encodeTuple [(keyPair c rp pq).1,(keyPair c rp pq).2])).getD 0 [],
    (decodeTuple 2 (encodeTuple [(keyPair c rp pq).1,(keyPair c rp pq).2])).getD 1 [])=_
  rw [show decodeTuple 2 (encodeTuple [(keyPair c rp pq).1,(keyPair c rp pq).2])=_ from decodeTuple_encodeTuple [(keyPair c rp pq).1,(keyPair c rp pq).2]]
  rfl
noncomputable def game (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (lim : Option ℕ) (A : Machine 2) (k : Word × Word) : PMF Signature.Outcome :=
  (Probability.PMF.pi (fun _ : Address h.maxInput => Probability.PMF.uniformOfFintype (BitString h.outLen))).bind fun f =>
    (A.runWith (channel h f i p lim k.2) (encodeTuple [Signature.paramsWord p,k.1]) []).bind (outcome h f p i k.1)
theorem experiment (c : Gen.Cfg) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) (ha : RSA.Admissible rp)
    (spec : c.Spec rp.primeBits (dWidth rp)) (ok : fb∈RSA.primePairs rp.primeBits rp.e)
    (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (installed : i.machine Signature.Alg.keyGen=machine c rp T fb) (lim : Option ℕ) (A : Machine 2) :
    ROMSignature.forgeExp h p i lim A=(pairSampler rp T fb).bind (game h p i lim A ∘ keyPair c rp) := by
  rw [FDHGeneratedKeyGame.generated]
  simp_rw [generated c rp T fb ha spec ok h p i installed,PMF.bind_map]
  rw [PMF.bind_comm];rfl
theorem transfer (c : Gen.Cfg) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) (ha : RSA.Admissible rp)
    (spec : c.Spec rp.primeBits (dWidth rp)) (ok : fb∈RSA.primePairs rp.primeBits rp.e)
    (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (installed : i.machine Signature.Alg.keyGen=machine c rp T fb) (lim : Option ℕ) (A : Machine 2) :
    prob (ROMSignature.forgeExp h p i lim A) (Signature.Wins p) ≤
      prob ((RSA.modLaw rp ⟨fb,ok⟩).bind (game h p i lim A ∘ keyPair c rp)) (Signature.Wins p)
        + 2*(primeRate rp)^T := by
  rw [experiment c rp T fb ha spec ok h p i installed]
  let K := game h p i lim A ∘ keyPair c rp
  let win := {v | Signature.Wins p v}
  have pos : 0≤primeRate rp^T := pow_nonneg (primeRate_nonneg rp (by have := ha.1;omega)) _
  have X := NumberKit.tsum_mul_le_of_dominated (pairSampler_dominated rp ⟨fb,ok⟩ (by have := ha.1;omega) T fb)
    (fun pq => (K pq).toOuterMeasure win) (fun pq => Probability.PMF.toOuterMeasure_le_one _ _)
  simp only [ENNReal.ofReal_one,one_mul,←PMF.toOuterMeasure_bind_apply] at X
  have finite : ((RSA.modLaw rp ⟨fb,ok⟩).bind K).toOuterMeasure win ≠ ⊤ := by
    exact Probability.PMF.toOuterMeasure_ne_top _ _
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite,ENNReal.ofReal_ne_top⟩) X
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (add_nonneg pos pos)] at hh
  simpa only [prob,win,K,two_mul] using hh
end Foundations.RSAFDHIntervalKeys
