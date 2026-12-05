import Definitions.Def_Foundations_SigmaPassiveGame
import Definitions.Def_Foundations_HomSigmaStat
import Definitions.Def_Foundations_GQSigmaStat
/-! # Canonical transcript interfaces of the two compiled Sigma simulators
Both simulators satisfy the native relay's serialization and support-width
obligations for every valid key and every challenge of the prescribed length. -/
namespace Foundations.SigmaRelayInstances
open SigabaNeo Cslib SigmaProtocol
def Canonical (R : Relation) (p : Params) (J : Impl sig) (T Z : ℕ) : Prop :=
  ∀ (y : R.Y) c, IsChal p c →
    (J.machine Alg.simulate).run (encodeTuple [paramsWord R p,R.encY y,c])=
      (SigmaProtocol.simulate p J y c).map (fun v => encodeTuple [v.1,v.2]) ∧
    ∀ v∈(SigmaProtocol.simulate p J y c).support,v.1.length=T ∧ v.2.length=Z
open HomSigmaTape HomSigmaProtocol in
theorem hom {G H : Type} [CommGroup G] [CommGroup H] {D : Encoding G H} {f : G →* H}
    {K : Kit} {μ : PMF G} (L : Laws D f K μ) (p : Params) (h : p.chalLen=K.challenge) :
    Canonical (relation D f) p (J D f K p) K.target K.group := by
  intro y c hc
  rw [HomSigmaProtocol.simulated L _ _ _ (hc.trans h),PMF.map_comp]
  refine ⟨sim L _ y c (hc.trans h),?_⟩
  intro a ha
  rw [PMF.mem_support_map_iff] at ha
  obtain ⟨z,_,rfl⟩ := ha
  exact ⟨L.dstLen _,L.srcLen _⟩
open GQSigmaProtocol GQSigmaTape GQTape in
theorem rsa (p : Params) (k n e s : ℕ) [NeZero n] (hw : n<2^(k+1)) (hn : 1<n) (he : e<2^(k+1)) :
    Canonical (R k n e hw) p (impl p k n e s hw) (k+1) (k+1) := by
  intro y c hc
  rw [GQSigmaProtocol.simulated p k n e s hw hn he y c hc,PMF.map_comp]
  refine ⟨simulator_law _ k _ n e s hn hw he y c hc,?_⟩
  intro a ha
  rw [PMF.mem_support_map_iff] at ha
  obtain ⟨z,_,rfl⟩ := ha
  simp [word]
open SigmaIDSimulation SigmaShares
open scoped ENNReal in
theorem reduction (R : Relation) (s : Params) (J : Impl sig) (p : ID.Params) (I : Impl ID.sig)
    (hz : SpecialSHVZK R s J) (Y T Z : ℕ) (abi : Canonical R s J T Z) (y : W → R.Y) (x : W → R.X)
    (keys : ∀ a∈(ID.gen p I).support,R.rel (x a.2) (y a.1) ∧ a.1.length=Y ∧ R.encY (y a.1)=a.1)
    (law : ∀ a∈(ID.gen p I).support,IDTranscript.transcript p I a.1 a.2=
      (convLaw s J (x a.2) (y a.1)).map (fun z => encodeTuple [z.1,z.2.1,z.2.2]))
    (A : Machine 4) (event : Set (W × ID.GameState)) :
    let P := (ID.paramsWord p).length
    let M := IDFixedChallengeRelay.publicSampler P Y s.chalLen (adapter J (paramsWord R s) P Y s.chalLen T Z).M
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event≤
      (ID.exp p I ID.Attack.direct (IDRelayTape.wrapper M (limbs2 P Y) (IDRelayGame.replyLimit I M) A)).toOuterMeasure event+
      A.time*((2:ℝ≥0∞)^s.secBits)⁻¹ := by
  apply SigmaPassiveGame.reduction R s J p I hz Y T Z y x (fun a ha => ⟨(keys a ha).1,(keys a ha).2.1⟩) law
  · intro a ha c hc
    simpa only [(keys a ha).2.2] using (abi (y a.1) c hc).1
  · intro a ha c hc
    exact (abi (y a.1) c hc).2
end Foundations.SigmaRelayInstances
