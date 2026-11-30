import Definitions.Def_Foundations_Yao_HybridRecords
import Definitions.Def_Foundations_Yao_GarbleBank

/-! The four sequential streams consumed by the hybrid wire bank come from
the honest prefix, contiguous ideal words, and clear circuit execution. -/
namespace Foundations.Yao.HybridLayout
open SigabaNeo Garbling HybridRecords HybridSeedRead OneShotSeed HybridCoins

def blockWidth (p : Params) (κ : ℕ) := (8*p.gates)*(κ+1)
def block (p : Params) (κ : ℕ) (seed : List Bool) (w : Fin (nW p)) := List.ofFn fun i : Fin (blockWidth p κ) =>
  seed.getD (coinCount p κ + (w.val*blockWidth p κ+i.val)) false

def wires (p : Params) (ι κ : ℕ) (seed : List Bool) (v : ℕ → Bool) : List Wire :=
  let ρ := (decode p ι κ seed).1
  List.ofFn fun w : Fin (nW p) => ⟨ρ.1 w, v w, List.ofFn (ρ.2 w false) ++ List.ofFn (ρ.2 w true),block p κ seed w⟩

theorem good (p : Params) (ι κ : ℕ) (seed : List Bool) (v : ℕ → Bool) :
    ∀ r ∈ wires p ι κ seed v, r.keys.length = 2*κ ∧ r.ideal.length = blockWidth p κ := by
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  simp [block];omega

theorem honest_layout (p : Params) (ι κ : ℕ) (seed : List Bool) (v : ℕ → Bool) (hs : seed.length = count p κ) :
    let rs := wires p ι κ seed v
    seed.take (coinCount p κ) = rs.map Wire.perm ++ rs.flatMap Wire.keys := by
  intro rs
  have hd : (seed.take (coinCount p κ)).length = coinCount p κ := by simp [hs,count]
  have h := GarbleBank.seed_layout p κ _ hd
  rw [← honest ι κ seed] at h
  simpa [rs,wires,GarbleBank.bits,GarbleBank.records,GarbleBank.keys,List.flatMap_def,Function.comp_def] using h

theorem ideal_layout (p : Params) (ι κ : ℕ) (seed : List Bool) (v : ℕ → Bool) (hs : seed.length = count p κ) :
    seed.drop (coinCount p κ) = (wires p ι κ seed v).flatMap Wire.ideal := by
  let m := nW p*blockWidth p κ
  let tail := seed.drop (coinCount p κ)
  have ht : tail.length = m := by simp [tail,m,hs,count,slots,blockWidth,Nat.mul_assoc]
  have he : tail = List.ofFn (PRF.wordFun m tail) := by
    change tail = PRF.funWord (PRF.wordFun m tail)
    rw [← ht,PRF.funWord_wordFun]
  change tail = _
  rw [he,List.ofFn_mul]
  simp only [wires,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext t
  simp [PRF.wordFun,tail,List.getD,List.getElem?_drop]

theorem clear_layout (p : Params) (ι κ : ℕ) (seed : List Bool) (f : Circuit) (x : List Bool)
    (hf : IsCircuit p f) (hx : IsInput p x) :
    (wires p ι κ seed (val f x)).map Wire.clear = f.wires x := by
  have hlen : (f.wires x).length = nW p := by rw [length_wires,hf.1,hx]
  apply List.ext_getElem
  · simp [wires,hlen]
  · intro i h₁ h₂
    simp [wires,val,List.getD,List.getElem?_eq_getElem h₂]

theorem block_at {p : Params} {ι : ℕ} (κ : ℕ) (seed : List Bool) (hs : seed.length = count p κ)
    (w : Fin (nW p)) (y : ↥(points p.gates ι)) :
    ((block p κ seed w).drop ((slot y).val*(κ+1))).take (κ+1) =
      PRF.funWord ((decode p ι κ seed).2 (w,y)) := by
  rw [ideal κ w y seed hs]
  have hh := offset_bound κ w y
  have hm : ((slot y).val+1)*(κ+1) ≤ blockWidth p κ := Nat.mul_le_mul_right _ (slot y).isLt
  rw [Nat.add_mul,Nat.one_mul] at hm
  apply List.ext_getElem
  · simp [block,hs,List.length_take,List.length_drop]; omega
  · intro i h₁ h₂
    simp only [List.getElem_take,List.getElem_drop,block,List.getElem_ofFn]
    have hpos : offset κ w y+i < seed.length := by
      simp only [List.length_take,List.length_drop] at h₂;omega
    have hadd : coinCount p κ+(w.val*blockWidth p κ+((slot y).val*(κ+1)+i)) = offset κ w y+i := by
      unfold offset blockWidth;ring
    simp [hadd,List.getD,List.getElem?_eq_getElem hpos]

end Foundations.Yao.HybridLayout
