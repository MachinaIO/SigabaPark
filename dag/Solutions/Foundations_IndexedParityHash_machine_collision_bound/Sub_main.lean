import Definitions.Def_Foundations_IndexedParityHash

open Foundations
open SigabaNeo Cslib HashIndexedXor IndexedParityTape IndexedParityLaw
open Foundations.IndexedParityHash

theorem solution {X : Type} [Fintype X] [DecidableEq X] (p : PRF.Params) (I : Impl PRF.sig)
    (wf : PRF.WellFormed p I) (sec : PRF.Secure p I) (L : ℕ)
    (e : (Fin L × X) ↪ (Fin p.inLen → Bool)) (u v : Fin L → Option X) (ne : u≠v) :
    let S := positions u
    let T := positions v
    let D := changed S T
    let t := Fintype.card D
    let tag := fun k (V : Finset (Fin L × X)) => ∑ i ∈ V, block p I k (e i)
    0<t ∧ t ≤ 2*L ∧
      prob (uniformWord p.keyLen) (fun k => tag k S = tag k T) ≤
        Real.sqrt ((IndexedParitySecurity.cost p t (schedule p e D) : ℝ)/2^p.secBits) + 1/(2:ℝ)^p.outLen := by
  exact Foundations.IndexedParityHash.indexed p I wf sec L e u v ne
