import Definitions.Def_Foundations_SigmaOrClosedViews
import Definitions.Def_Foundations_SigmaOrClosedSound

/-! Exact special HVZK for the native OR construction. With a left witness,
translation by the public challenge interchanges the two uniform XOR shares. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Foundations.SigmaOrClosedSecurity
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaOrClosedABI SigmaOrClosedViews
variable {R S : Relation} {p : Params} {A B : Interface} (a : Branch R p A) (b : Branch S p B)
local notation "ORel" => relation R S
local notation "pw" => paramsWord ORel p
local notation "J" => SigmaOrClosedABI.implementation A B pw p.chalLen
include a b

theorem left (x : R.X) (y : (R.Y × S.Y)) (c : List Bool) (hc : IsChal p c) :
    honestGiven (R:=ORel) p J (.inl x) y c = (uniformWord p.chalLen).bind fun d =>
      SigmaCompose.pair (honestGiven (R:=R) p A.impl x y.1 (OTP.xorWord c d)) (simulate (R:=S) p B.impl y.2 d)
        (view (OTP.xorWord c d)) := by
  unfold honestGiven
  rw [left_first a b]
  simp only [SigmaCompose.pair,PMF.bind_bind,PMF.bind_map,PMF.map_bind,Function.comp_def]
  apply RSATDF.MachAssembly.bind_congr_support
  intro d hd
  have H := BitString.length_of_mem_support_uniformList hd
  apply RSATDF.MachAssembly.bind_congr_support
  intro l hl
  conv_rhs => enter [2,z];rw [←PMF.bind_pure_comp]
  rw [PMF.bind_comm (respond (R:=R) p A.impl x y.1 l.2 (OTP.xorWord c d))]
  apply RSATDF.MachAssembly.bind_congr_support
  intro r hr
  change (respond (R:=ORel) p J (.inl x) y (encodeTuple [d,l.2,r.2]) c).map _=_
  rw [left_second a b x y d l.2 r.2 c H hc (a.firstSize _ _ _ hl).2 (b.simSize _ _ H _ hr).2]
  simp only [PMF.map_comp,Function.comp_def,view,state]
  rw [←PMF.bind_pure_comp]
  rfl

theorem right (x : S.X) (y : (R.Y × S.Y)) (c : List Bool) (hc : IsChal p c) :
    honestGiven (R:=ORel) p J (.inr x) y c = (uniformWord p.chalLen).bind fun d =>
      SigmaCompose.pair (simulate (R:=R) p A.impl y.1 d) (honestGiven (R:=S) p B.impl x y.2 (OTP.xorWord c d)) (view d) := by
  unfold honestGiven
  rw [right_first a b]
  simp only [SigmaCompose.pair,PMF.bind_bind,PMF.bind_map,PMF.map_bind,Function.comp_def]
  apply RSATDF.MachAssembly.bind_congr_support
  intro d hd
  have H := BitString.length_of_mem_support_uniformList hd
  apply RSATDF.MachAssembly.bind_congr_support
  intro l hl
  apply RSATDF.MachAssembly.bind_congr_support
  intro r hr
  change (respond (R:=ORel) p J (.inr x) y (encodeTuple [d,l.2,r.2]) c).map _=_
  rw [right_second a b x y d l.2 r.2 c H hc (a.simSize _ _ H _ hl).2 (b.firstSize _ _ _ hr).2]
  simp only [PMF.map_comp,Function.comp_def,view,state]

theorem hvzk (hA : SpecialHVZK R p A.impl) (hB : SpecialHVZK S p B.impl) : SpecialHVZK ORel p J := by
  constructor
  · intro y c hc tz htz
    rw [simulated a b _ _ hc,PMF.mem_support_bind_iff] at htz
    obtain ⟨d,hd,htz⟩ := htz
    have H := BitString.length_of_mem_support_uniformList hd
    have E : IsChal p (OTP.xorWord c d) := by simpa [IsChal] using hc
    obtain ⟨l,hl,r,hr,rfl⟩ := SigmaCompose.mem_pair.mp htz
    have u := a.simSize _ _ H _ hl
    have v := b.simSize _ _ E _ hr
    exact (SigmaOrClosedSound.accepts a b y _ _ _ _ _ _ u.1 v.1 hc H u.2 v.2).mpr ⟨hA.1 _ _ H _ hl,hB.1 _ _ E _ hr⟩
  · intro w y hw c hc
    rw [simulated a b _ _ hc]
    cases w with
    | inl w =>
      rw [left a b _ _ _ hc]
      have perm : (uniformWord p.chalLen).map (OTP.xorWord c)=uniformWord p.chalLen := by
        simpa only [←PMF.bind_pure_comp,Function.comp_def,show c.length=p.chalLen from hc] using StreamCipher.uniformWord_bind_xorWord p.chalLen c hc.le
      conv_lhs => rw [←perm,PMF.bind_map]
      apply RSATDF.MachAssembly.bind_congr_support
      intro d hd
      have D := BitString.length_of_mem_support_uniformList hd
      have E : IsChal p (OTP.xorWord c d) := by simpa [IsChal] using hc
      simp only [Function.comp_apply,OTP.xorWord_cancel c d ((show c.length=p.chalLen from hc).trans D.symm),hA.2 w y.1 hw _ E]
    | inr w =>
      rw [right a b _ _ _ hc]
      apply RSATDF.MachAssembly.bind_congr_support
      intro d _
      rw [hB.2 w y.2 hw _ (by simpa [IsChal] using hc : IsChal p (OTP.xorWord c d))]

theorem correct (hA : SpecialHVZK R p A.impl) (hB : SpecialHVZK S p B.impl) : Correct ORel p J := by
  have h := hvzk a b hA hB
  intro x y hxy c hc tz htz
  rw [←h.2 _ _ hxy _ hc] at htz
  exact h.1 _ _ hc _ htz

end Foundations.SigmaOrClosedSecurity
