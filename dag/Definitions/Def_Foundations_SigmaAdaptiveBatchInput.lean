import Definitions.Def_Foundations_SigmaAdaptiveBatchLaw

namespace Foundations.SigmaAdaptiveBatchInput
open SigabaNeo SigabaNeo.Tape Cslib IDNamedFork SigmaReplayTapeLayout SigmaAdaptiveStop
open SigmaAdaptiveQueue SigmaAdaptiveBatchLaw SigmaAdaptiveHandoff SigmaSessionInitTape
def cols {B h : ℕ} (A : Machine 1) (x coins : List Bool) (v : Fin B → C h) (g : ℕ) (j : Fin B) (k : Fin (g+1)) :=
  marked A x coins v j k.val
def recBits {B : ℕ} (records : Fin B → List Bool) (r : ℕ) (j : Fin B) (k : Fin r) := (records j)[k.val]?.getD false
def packet (i : Config) {h : ℕ} (A : Machine 1) (x coins : List Bool) (v : Fin i.B → C h)
    (flags : Fin i.B → Bool) (records : Fin i.B → List Bool) : Input :=
  ⟨coins,full v,full (cols A x coins v i.g),full (fun j (_ : Fin 1) => flags j),full (recBits records i.record)⟩
theorem atBit {B w : ℕ} (t : Fin B → C w) (j : Fin B) (k : Fin w) :
    hd ((full t).drop (j.val*w+k.val))=t j k := by
  have chunk := SigmaBookBitmap.chunk t j
  have entry := congrArg (fun s : List Bool => s[k.val]?) chunk
  simp only [List.getElem?_take,k.isLt,ite_true,List.getElem?_drop,List.getElem?_ofFn,dif_pos k.isLt] at entry
  change ((full t).drop (j.val*w+k.val)).headD false=_
  rw [List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_drop,Nat.add_zero,entry]
  rfl
theorem layout (i : Config) {h : ℕ} (A : Machine 1) (x coins : List Bool) (v : Fin i.B → C h)
    (flags : Fin i.B → Bool) (records : Fin i.B → List Bool) (cg : coins.length=i.g) (vn : i.B*h=i.n)
    (sz : ∀ j,(records j).length=i.record) :
    Layout i h A x v flags records (packet i A x coins v flags records) := by
  refine ⟨cg,rfl,vn,?_,?_,?_,sz⟩
  · intro j k hk
    exact atBit (cols A x coins v i.g) j ⟨k,by omega⟩
  · intro j;simpa [packet] using SigmaBookBitmap.chunk (fun j (_ : Fin 1) => flags j) j
  · intro j
    change ((full (recBits records i.record)).drop (j.val*i.record)).take i.record=records j
    rw [SigmaBookBitmap.chunk]
    apply List.ext_getElem
    · simp [sz]
    · intro k hl hr
      simp only [List.getElem_ofFn,recBits,List.getElem?_eq_getElem hr,Option.getD_some]
theorem run (i : Config) {h : ℕ} (N : ℕ) (A : Machine 1) (x coins : List Bool) (v : Fin i.B → C h)
    (flags : Fin i.B → Bool) (records : Fin i.B → List Bool) (cg : coins.length=i.g) (vn : i.B*h=i.n)
    (sz : ∀ j,(records j).length=i.record) (fit : (encodeTuple (fields (packet i A x coins v flags records))).length≤N)
    (pos : 0 < i.B) :
    let xs := List.ofFn fun j => rowOf i A x coins v j (flags j) (records j)
    (SigmaAdaptiveBatch.machine i N h).run (encodeTuple (fields (packet i A x coins v flags records)))=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (slot i) i.a (kernel i)) i.K
        (SigmaSessionQueue.load i.B (slot i) i.a (selected xs))).map SigmaReplayQueue.pack := by
  exact SigmaAdaptiveBatchLaw.run (layout i A x coins v flags records cg vn sz) N fit pos
end Foundations.SigmaAdaptiveBatchInput
