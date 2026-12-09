import Definitions.Def_Foundations_FSConversationInstall

/-! The selected computational-HVZK conversation is consumed by an explicit
closed tape program. Both worlds yield the correct proof, private table and
two logs, including when a previously programmed coordinate is overwritten. -/
namespace Foundations.FSConversationPhysical
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational
open FSProgrammedOutputTape FSConversationInstall
private theorem decode {X : Type} (f : X ↪ Word) (x : X) : decodeBy f (f x)=some x := by
  classical
  unfold decodeBy
  split
  · rename_i h;congr 1;exact f.injective h.choose_spec
  · grind

noncomputable def reply (N : ℕ) (label : Word) (s : ROM.State) (raw : Word × Bool) :=
  (machine N).M.run (encodeTuple (raw.1::tail label s))

theorem selected (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (x : R.X) (y : R.Y)
    (valid : R.rel x y) (b : Bool) (s : ROM.State) (label : Word) (N : ℕ)
    (fits : ∀ raw ∈ (chvzkOracle R p I b (0,encodeTuple [R.encX x,R.encY y]) false).support,
      (encodeTuple (raw.1::tail label s)).length≤N) :
    (chvzkOracle R p I b (0,encodeTuple [R.encX x,R.encY y]) false).bind (reply N label s) =
      (if b then simulated p I y s label else programmed p I x y s label).map packed := by
  rw [←embedded R p I x y valid s label b,PMF.map_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro raw hr
  have hN := fits raw hr
  have pair := CPACipher.decodeArgs_encodeTuple [R.encX x,R.encY y]
  simp only [List.length_cons,List.length_nil] at pair
  simp only [chvzkOracle,Bool.false_eq_true,ite_false,pair,decode,valid,ite_true,PMF.mem_support_map_iff] at hr
  obtain ⟨⟨t,c,z⟩,_,rfl⟩ := hr
  change _=PMF.pure (packed (post label s (encodeTuple [t,c,z],true)))
  rw [post_encode]
  exact FSConversationInstall.run N label t c z s hN

end Foundations.FSConversationPhysical
