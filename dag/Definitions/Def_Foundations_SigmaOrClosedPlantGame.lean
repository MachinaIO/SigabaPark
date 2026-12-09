import Definitions.Def_Foundations_SigmaOrClosedPlant

/-! The physical external-key planting machine realizes the typed starting
distribution of the active OR identification reduction. -/
namespace Foundations.SigmaOrClosedPlant
open SigabaNeo Cslib SigmaAndABI

theorem game_start {X Y S : Type} (xword : X → W) (yword : Y → W) (out : (Y × Y) × S → W)
    (right : Bool) (i : Input) (keys : PMF (X × Y)) (probe : Sum X X → Y × Y → PMF S)
    (hg : i.G.run (encodeTuple [i.header])=keys.map (fun k => SigmaORView.report (yword k.2,xword k.1)))
    (hx : ∀ k∈keys.support,(xword k.1).length=i.v)
    (hy : ∀ y,(yword y).length=i.u)
    (hb : ∀ (x : Sum X X) (y : Y × Y),
      i.B.run (encodeTuple [x.elim (fun v => true::xword v) (fun v => false::xword v),encodeTuple [yword y.1,yword y.2]])=
        (probe x y).map (fun s => out (y,s))) (y : Y) :
    (start right i.header i.u i.v i.G i.B).M.run (encodeTuple [yword y])=
      (SigmaOrActive.start keys probe right y).map out := by
  let words := fun k : X × Y => (yword k.2,xword k.1)
  have call : i.G.run (encodeTuple [i.header])=(keys.map words).map SigmaORView.report := by
    rw [PMF.map_comp];exact hg
  have width : ∀ k∈(keys.map words).support,k.1.length=i.u ∧ k.2.length=i.v := by
    intro k h
    rw [PMF.mem_support_map_iff] at h
    obtain ⟨v,hv,rfl⟩ := h
    exact ⟨hy _,hx _ hv⟩
  rw [law _ _ _ _ _ _ _ (hy y) _ call width,PMF.bind_map,SigmaOrActive.start,PMF.map_bind]
  apply congrArg (PMF.bind keys)
  funext k
  dsimp only [Function.comp_apply,words]
  rw [←placed xword yword right k y,hb,PMF.map_comp]
  rfl

end Foundations.SigmaOrClosedPlant
