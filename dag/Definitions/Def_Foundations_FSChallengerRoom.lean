import Definitions.Def_Foundations_FSPivotExchange
import Definitions.Def_Foundations_SchnorrID_LawsVoid

/-! # Explicit transcript cap for the external computational HVZK challenger
The larger of the honest and simulated transcript lengths is bounded using the
three actual Sigma-machine clocks. The selected physical exchange therefore
admits arbitrary public requests without an answer-length premise. -/
namespace Foundations.FSChallengerRoom
open Cslib SigabaNeo ROM SigmaProtocol SigabaNeo.Tape.Prog FSHVZKPackets FSCacheTape
variable (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
def limit := 2*((I.machine Alg.commit).time+(I.machine Alg.respond).time+2*(I.machine Alg.simulate).time+p.chalLen)+3
private theorem pair (a : SigmaProtocol.Alg) (xs : List Word) (r : Word × Word) (mem : r∈(out2 I a (paramsWord R p) xs).support) :
    r.1.length≤(I.machine a).time ∧ r.2.length≤(I.machine a).time := by
  rw [out2,SigabaNeo.Impl.run,PMF.map_comp,PMF.mem_support_map_iff] at mem
  obtain ⟨w,hw,rfl⟩ := mem
  have fit := ElGamalM.length_le_time_of_mem _ _ _ hw
  exact ⟨(SchnorrID.length_getD_decodeTuple_le _ _ _).trans fit,(SchnorrID.length_getD_decodeTuple_le _ _ _).trans fit⟩
private theorem response (x : R.X) (y : R.Y) (st c z : Word) (hz : z∈(respond p I x y st c).support) :
    z.length≤(I.machine Alg.respond).time := by
  rw [respond,out1,SigabaNeo.Impl.run,PMF.map_comp,PMF.mem_support_map_iff] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  exact (SchnorrID.length_getD_decodeTuple_le _ _ _).trans (ElGamalM.length_le_time_of_mem _ _ _ hw)
private theorem lawSize (x : R.X) (y : R.Y) (b : Bool) (v : Word × Word × Word)
    (hv : v∈(if b then simConvLaw p I y else convLaw p I x y).support) :
    (encodeTuple [v.1,v.2.1,v.2.2]).length≤limit p I := by
  cases b
  · simp only [Bool.false_eq_true,ite_false,convLaw] at hv
    obtain ⟨c,hc,hv⟩ := (PMF.mem_support_bind_iff ..).mp hv
    obtain ⟨tz,htz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    obtain ⟨ts,hts,htz⟩ := (PMF.mem_support_bind_iff ..).mp htz
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp htz
    have T := (pair R p I Alg.commit _ ts hts).1
    have Z := response R p I x y ts.2 c z hz
    have C := BitString.length_of_mem_support_uniformList hc
    simp [limit,encodeTuple_cons,encodeTuple_nil];omega
  · simp only [ite_true,simConvLaw] at hv
    obtain ⟨c,hc,hv⟩ := (PMF.mem_support_bind_iff ..).mp hv
    obtain ⟨tz,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    obtain ⟨T,Z⟩ := pair R p I Alg.simulate _ tz hz
    have C := BitString.length_of_mem_support_uniformList hc
    simp [limit,encodeTuple_cons,encodeTuple_nil];omega
theorem answer (b : Bool) (w : Word) (used : Bool) (a : Word × Bool)
    (ha : a ∈ (chvzkOracle R p I b (0,w) used).support) : a.1.length≤limit p I := by
  classical
  unfold chvzkOracle at ha
  split at ha
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp ha;simp
  · split at ha
    · split at ha
      · split at ha
        · obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
          exact lawSize R p I _ _ b v hv
        · obtain rfl := (PMF.mem_support_pure_iff ..).mp ha;simp
      · obtain rfl := (PMF.mem_support_pure_iff ..).mp ha;simp
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp ha;simp
theorem exchange_law (h : ROM.Params) (b : Bool) (n : ℕ) (w : Word) (s : ROM.State) (hw : w.length≤n) (ht : (wire s.table).length≤n) :
    FSPivotExchange.transaction R p I b (n+limit p I) w s=
      ((stage R p I h true false (0,w) s).bind (exchange R p I b false)).map
        (fun a => (encodeTuple [a.1,wire a.2.1.table],a.2.2)) := by
  apply FSPivotExchange.law _ _ _ _ _ _ _ _ (by omega) (by omega)
  intro a ha;exact (answer R p I b w false a ha).trans (Nat.le_add_left _ _)
end Foundations.FSChallengerRoom
