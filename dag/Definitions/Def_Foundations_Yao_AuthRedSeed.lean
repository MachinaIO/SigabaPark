import Definitions.Def_Foundations_Yao_OneShotSeed
import Definitions.Def_Foundations_Impl_Yao_AuthHyb

/-! In the authenticity game the answer and inactive keys must use the same coins.
A polynomial-length seed suffices for their joint law, even for adaptive adversaries. -/
namespace Foundations.Yao.AuthRedSeed
open SigabaNeo Garbling Cslib HybridCoins

abbrev Secret (p : Params) (κ : ℕ) := Circuit × List Bool × Rand p κ

def project {p : Params} {ι κ : ℕ} (s : Circuit × List Bool × HR p ι κ) : Secret p κ :=
  (s.1,s.2.1,s.2.2.1)

def answer (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (j : ℕ)
    (bank : List Bool) (f : Circuit) (x seed : List Bool) : List Bool × Secret p κ :=
  let c := OneShotSeed.decode p ι κ seed
  (stepView p ι κ F f (val f x) j (OneShotLocal.read (HostBatch.points ι p.gates) bank)
    (c.1,extendRF c.2), f,x,c.1)

noncomputable def sampled (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (j : ℕ) (bank : List Bool) (f : Circuit) (x : List Bool) :=
  (uniformWord (OneShotSeed.count p κ)).map (answer p ι κ F j bank f x)

theorem answer_law (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (j : ℕ)
    (h : List Bool → List Bool) (f : Circuit) (hg : f.gates.length = p.gates) (x : List Bool) :
    (ansS p ι κ F j h f x).map (fun c => (c.1,project c.2)) =
      sampled p ι κ F j (HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)) f x := by
  let b := HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)
  let g := fun c : Rand p κ × Bank p ι κ =>
    (stepView p ι κ F f (val f x) j (OneShotLocal.read (HostBatch.points ι p.gates) b)
       (c.1,extendRF c.2), f,x,c.1)
  change _ = PMF.map (g ∘ OneShotSeed.decode p ι κ) _
  rw [← PMF.map_comp,OneShotSeed.decode_law,ansS,PMF.map_comp,unif_prod_map,unif_prod_map]
  congr 1
  funext ρ
  rw [← uniform_restrict p ι κ,PMF.map_comp]
  congr 1
  funext R
  simp only [Function.comp_apply,g,b,project,OneShotLocal.view_cached p ι κ F f hg,
    view_restrict p ι κ F f hg]

def event (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (j : ℕ)
    (h : List Bool → List Bool) (r : List Bool × Option (Secret p κ)) : Prop :=
  ∃ s, r.2 = some s ∧ ∃ t < p.outputs,
    (outW s.1 t ≠ j ∧ ForgeAt p s.1 s.2.1 s.2.2 r.1 t) ∨
    (outW s.1 t = j ∧ TestAt p ι κ F h r.1 t)

theorem event_project {p : Params} {ι κ : ℕ} (F : List Bool → List Bool → List Bool)
    (j : ℕ) (h : List Bool → List Bool) (r : List Bool × Option (Circuit × List Bool × HR p ι κ)) :
    BEv p F j h r ↔ event p ι κ F j h (r.1,r.2.map project) := by
  rcases r with ⟨Y,_ | ⟨f,x,⟨⟨r,k⟩,R⟩⟩⟩ <;> simp [BEv,event,project]

theorem run_law (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (j : ℕ) (h : List Bool → List Bool) (A : Machine 1) :
    (runS p A (ansS p ι κ F j h)).map (bitW (BEv p F j h)) =
      (runS p A (sampled p ι κ F j (HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)))).map
        (bitW (event p ι κ F j h)) := by
  rw [← runS_mapState p A _ _ project (fun f x hf _ => answer_law p ι κ F j h f hf.1 x),
    PMF.map_comp]
  apply congrArg (fun g => PMF.map g _)
  funext r
  exact bitW_congr _ _ _ _ (event_project F j h r)

end Foundations.Yao.AuthRedSeed
