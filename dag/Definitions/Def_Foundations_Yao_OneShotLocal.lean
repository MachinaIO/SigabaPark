import Definitions.Def_Foundations_Yao_HostBatch
import Definitions.Def_Foundations_Yao_HybridCoins
import Definitions.Def_Foundations_Yao_OneShotParse

/-! With host replies prefetched, all remaining work of a one-shot hybrid
is local. Its exact law uses only the finite bank of distinct ideal points. -/

namespace Foundations.Yao.OneShotLocal
open SigabaNeo Garbling Turing.MultiTapeTM

def read (zs : List (List Bool)) (bank z : List Bool) :=
  ((frames bank)[zs.idxOf z]?).getD []

theorem read_reply (h : List Bool → List Bool) (l : ℕ) (zs : List (List Bool))
    (z : List Bool) (hz : z ∈ zs) :
    read zs (HostBatch.reply h l zs) z = (h z).take l := by
  simp only [read,HostBatch.reply,encodeTuple,frames_encList,List.getElem?_map,List.getElem?_idxOf hz]
  rfl

theorem mem_points {ι g j : ℕ} (hj : j < g) (a b side : Bool) :
    pt ι j a b side ∈ HostBatch.points ι g := by
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_range.mpr hj,?_⟩
  cases a <;> cases b <;> cases side <;> simp

theorem view_cached (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (hg : f.gates.length = p.gates) (v : ℕ → Bool) (i : ℕ)
    (h : List Bool → List Bool) (σ : HR p ι κ) :
    let zs := HostBatch.points ι p.gates
    stepView p ι κ F f v i (read zs (HostBatch.reply h (κ+1) zs)) σ =
      stepView p ι κ F f v i h σ := by
  dsimp only
  rw [← stepView_take_masks,← stepView_take_masks p ι κ F f v i h]
  unfold viewW
  congr 2
  apply congrArg (garbledF f)
  apply tables_congr
  intro j hj a b
  simp only [Nat.zero_add]
  have hm (w : ℕ) (u side : Bool) :
      (maskS F v i (read (HostBatch.points ι p.gates)
        (HostBatch.reply h (κ+1) (HostBatch.points ι p.gates))) σ w u (pt ι j a b side)).take (κ+1) =
        (maskS F v i h σ w u (pt ι j a b side)).take (κ+1) := by
    simp only [maskS]
    split <;> try rfl
    rw [read_reply _ _ _ _ (mem_points (hg ▸ hj) ..),List.take_take,Nat.min_self]
  simp only [row,hm]

noncomputable def localAns (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (j : ℕ) (bank : List Bool) (f : Circuit) (x : List Bool) : PMF (List Bool) :=
  (unif (Rand p κ)).bind fun ρ => (unif (HybridCoins.Bank p ι κ)).map fun B =>
    stepView p ι κ F f (val f x) j (read (HostBatch.points ι p.gates) bank) (ρ,HybridCoins.extendRF B)

theorem localAns_reply (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (j : ℕ) (h : List Bool → List Bool) (f : Circuit) (hg : f.gates.length = p.gates) (x : List Bool) :
    localAns p ι κ F j (HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)) f x =
      stepAns p ι κ F f (val f x) j h := by
  unfold localAns
  rw [HybridCoins.stepAns_compact p ι κ F f hg]
  simp only [view_cached p ι κ F f hg]

end Foundations.Yao.OneShotLocal
