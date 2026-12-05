import Definitions.Def_Foundations_IDPublicWitness
import Definitions.Def_Foundations_IDBankSamplingError
/-! # Statistical transcript comparison at a fixed generated key
The one-sided statistical loss is measured before the fork. The challenge
bank, private coins and honest key distribution remain common to both games. -/
namespace Foundations.IDStatisticalViews
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork IDNamedBankGame
open scoped ENNReal
attribute [local irreducible] IDPublicNomination.machine IDNamedClient.machine IDPublicWitness.build IDRepeatedHost.real
set_option maxRecDepth 8192
noncomputable def played (r : ℕ) (d : ID.Params) (I : Impl ID.sig) (A : Machine 4) (vk sk : W) : ℝ≥0∞ :=
  (A.runWith (IDRepeatedHost.host d I vk sk) (IDRelayGame.input d vk) (IDRepeatedHost.initial r)).map
    (fun a => (IDRepeatedHost.winner a.2.2).isSome) true
noncomputable def judged (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params)
    (B : Machine 1) (y : R.Y) (vk : W) : ℝ≥0∞ := branch r R p J y B (IDRelayGame.input d vk) true
theorem singleKey (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params) (I : Impl ID.sig)
    (A : Machine 4) (M : Machine) (y : R.Y) (vk sk : W) (keep : W → W) (δ : ℝ≥0∞)
    (key : vk.length ≤ (I.machine ID.Alg.gen).time)
    (law : IDDirectBridge.Laws d I p.chalLen vk keep (Accepting p J y))
    (close : IDTranscriptError.Close (IDTranscript.transcript d I vk sk) (M.run (IDRelayGame.input d vk)) δ)
    (width : ∀ w∈(M.run (IDRelayGame.input d vk)).support,w.length ≤ IDHonestReply.limit I) :
    played r d I A vk sk ≤ judged r R p J d (IDPublicNomination.machine (IDGeneratedSessions.config d I r p.chalLen A) A M)
      y vk + A.time*δ := by
  unfold played judged
  let x := IDRelayGame.input d vk
  have fit (vs) (hv : vs∈(PMF.iid (M.run x) A.time).support) :
      (encodeTuple (List.ofFn vs)).length ≤ A.time*(2*IDHonestReply.limit I+1) := by
    have short : ∀ w∈List.ofFn vs,w.length ≤ IDHonestReply.limit I := by
      intro w hw;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
      exact width _ ((PMF.mem_support_iid_iff _ _).mp hv j)
    simpa only [List.length_ofFn] using IDRegisterWidth.frames (List.ofFn vs) _ short
  have n := machine_branch r R p J y A d I vk M keep key law fit
  have h := honest r R p J y A d I vk sk x keep law
  let F := fun ts : Fin A.time → W => (uniformWord A.time).bind fun b =>
    (PMF.uniformOfFintype (Fin r → C p.chalLen)).map fun v => score R p J y A x keep (List.ofFn ts) b v
  have mid := IDBankSamplingError.iid _ _ δ close A.time F
  exact (congrArg (fun D : PMF Bool => D true) h.symm).le.trans
    (mid.trans_eq (congrArg (fun D : PMF Bool => D true+A.time*δ) n.symm))
end Foundations.IDStatisticalViews
