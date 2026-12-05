import Definitions.Def_Foundations_HybridROMExtraction

/-! # Recognizing the hidden encapsulation preimage on arbitrary words
Only candidates in the support of the public sampler can be tested by
image equality. Otherwise the evaluator's behavior is unrestricted. -/
namespace Foundations.HybridROMDomainTest
open SigabaNeo HybridROMCPA HybridROMExtraction
variable (p : TDF.Params) (I : SigabaNeo.Impl TDF.sig)

theorem inverse_of_image (hc : TDF.Correct p I) {pk sk x y : List Bool}
    (hk : (pk,sk) ∈ (TDF.keyGen p I).support) (hx : x ∈ (TDF.samp p I pk).support)
    (hy : y ∈ (TDF.eval p I pk x).support) :
    ∀ z ∈ (TDF.invert p I sk y).support,z=x := by
  intro z hz
  have hs : z ∈ ((TDF.eval p I pk x).bind (TDF.invert p I sk)).support :=
    (PMF.mem_support_bind_iff ..).mpr ⟨y,hy,hz⟩
  rw [(PMF.apply_eq_one_iff ..).mp (hc.1 pk sk x hk hx)] at hs
  exact hs

theorem unique (hc : TDF.Correct p I) {pk sk x u y : List Bool}
    (hk : (pk,sk) ∈ (TDF.keyGen p I).support) (hx : x ∈ (TDF.samp p I pk).support)
    (hu : u ∈ (TDF.samp p I pk).support) (hy : y ∈ (TDF.eval p I pk x).support)
    (hv : y ∈ (TDF.eval p I pk u).support) : u=x := by
  obtain ⟨z,hz⟩ := (TDF.invert p I sk y).support_nonempty
  exact (inverse_of_image p I hc hk hu hv z hz).symm.trans (inverse_of_image p I hc hk hx hy z hz)

def test (member : ROM.Word → ROM.Word → Bool) (image : ROM.Word → ROM.Word → ROM.Word)
    (pk y w : ROM.Word) := member pk w && decide (image pk w=y)

theorem correct (hc : TDF.Correct p I) (member : ROM.Word → ROM.Word → Bool)
    (image : ROM.Word → ROM.Word → ROM.Word)
    (domain : ∀ pk w,member pk w=true ↔ w∈(TDF.samp p I pk).support)
    (evaluator : ∀ pk w,TDF.eval p I pk w=PMF.pure (image pk w))
    (a : TDF.Instance) (ha : a∈(TDF.draw p I).support) (w : ROM.Word) :
    test member image a.pk a.y w=true ↔ w=a.x := by
  obtain ⟨⟨pk,sk⟩,hk,ha⟩ := (PMF.mem_support_bind_iff ..).mp ha
  obtain ⟨x,hx,ha⟩ := (PMF.mem_support_bind_iff ..).mp ha
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,domain]
  constructor
  · rintro ⟨hw,eq⟩
    exact unique p I hc hk hx hw hy (by rw [evaluator,eq];simp)
  · rintro rfl
    rw [evaluator,PMF.mem_support_pure_iff] at hy
    exact ⟨hx,hy.symm⟩

end Foundations.HybridROMDomainTest
