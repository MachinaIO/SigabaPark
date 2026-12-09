import Definitions.Def_Foundations_HORST
import Definitions.Def_Foundations_MerkleTree_ImplementationP

/-! # Raw Merkle root and opening machines for individual-path HORST
The data set consists of preimages in lexicographic index order. The native
ADS proof serializes the HORST siblings bottom up. -/
namespace Foundations.HORSTPathMachine
open SigabaNeo HORST MerkleTree
abbrev W := List Bool

def leaves {α : Type} : (d : ℕ) → (Index d → α) → List α
  | 0,t => [t Fin.elim0]
  | d+1,t => leaves d (fun j => t (Fin.cons false j)) ++ leaves d (fun j => t (Fin.cons true j))

theorem count {α : Type} : ∀ d (t : Index d → α), (leaves d t).length=2^d
  | 0,_ => rfl
  | d+1,t => by simp [leaves,count d,pow_succ,Nat.mul_two]

theorem halves {α : Type} (d : ℕ) (t : Index (d+1) → α) :
    (leaves (d+1) t).take (2^d)=leaves d (fun j => t (Fin.cons false j)) ∧
    (leaves (d+1) t).drop (2^d)=leaves d (fun j => t (Fin.cons true j)) := by
  simp only [leaves]
  rw [←count d (fun j => t (Fin.cons false j))]
  simp

def slot : (d : ℕ) → Index d → ℕ
  | 0,_ => 0
  | d+1,i => (if i 0 then 2^d else 0)+slot d (Fin.tail i)

theorem small : ∀ d (i : Index d),slot d i<2^d
  | 0,_ => by simp [slot]
  | d+1,i => by have h:=small d (Fin.tail i);simp only [slot,pow_succ];split <;> omega

def node (g : W → W) (p : W × W) := g (p.1++p.2)

theorem rootLaw (g : W → W) : ∀ d (t : Index d → W),
    root g d (leaves d t)=tree (node g) d (g ∘ t)
  | 0,_ => rfl
  | d+1,t => by rw [root,(halves d t).1,(halves d t).2,rootLaw g d,rootLaw g d];rfl

theorem pathLaw (g : W → W) : ∀ d (t : Index d → W) (i : Index d),
    path g d (leaves d t) (slot d i)=(siblings (node g) d (g ∘ t) i).reverse
  | 0,_,_ => rfl
  | d+1,t,i => by
    have h:=small d (Fin.tail i)
    cases hb : i 0 <;>
      simp [path,slot,hb,h,(halves d t).1,(halves d t).2,pathLaw g d,rootLaw,siblings,Function.comp_def]

theorem membership {α : Type} : ∀ d (t : Index d → α), ∀ x∈leaves d t,∃ i,t i=x
  | 0,t,x,h => ⟨Fin.elim0,by simpa [leaves,eq_comm] using h⟩
  | d+1,t,x,h => by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,hi⟩ := membership d _ _ h;exact ⟨Fin.cons false i,hi⟩
    · obtain ⟨i,hi⟩ := membership d _ _ h;exact ⟨Fin.cons true i,hi⟩

theorem native (q : MerkleTree.Params) (k b : ℕ) (ht : 0<q.digestLen) (H : Impl CRHash.sig)
    (f : W → W → W) (hf : CompressesBy q k H f) (wd : CRHash.WellDefined (hParams q k) H)
    (key : W) (hk : key∈(CRHash.setup (hParams q k) H).support)
    (t : Index q.depth → W) (width : ∀ i,(t i).length=q.itemLen) (i : Index q.depth) :
    let T := leaves q.depth t
    let j := slot q.depth i
    let M := MTU.implementation q k b H
    ADS.hash (adsParams q b) M key T=PMF.pure (tree (node (f key)) q.depth (f key ∘ t)) ∧
    ADS.prove (adsParams q b) M key (j+1) (T.getD j []) T=
      PMF.pure (encodeTuple (siblings (node (f key)) q.depth (f key ∘ t) i).reverse) := by
  dsimp only
  have data : ADS.IsDataSet (adsParams q b) (leaves q.depth t) := by
    refine ⟨count ..,?_⟩;intro x hx;obtain ⟨u,rfl⟩ := membership _ _ _ hx;exact width u
  obtain ⟨hash,opening⟩ := (MTU.isMT_implementation q k b ht H f hf wd).2.2.1 key hk _ data
  have lim := small q.depth i
  have h := opening (slot q.depth i+1) (by omega) (by omega)
  simpa only [Nat.add_sub_cancel,rootLaw,pathLaw] using And.intro hash h
end Foundations.HORSTPathMachine
