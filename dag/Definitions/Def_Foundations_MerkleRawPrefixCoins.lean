import Definitions.Def_Foundations_MerkleSigningPRF
import CslibFrontier.Probability.PMF.Uniform
/-! # Independent coins at the actual encoded Merkle prefix addresses
The delimiter survives a raw bit-prefix lookup even when the prefix itself
ends in zeroes. Restricting the ordinary ideal PRF table to these wire
addresses gives independent uniform values on every finite prefix set. -/
namespace Foundations.MerkleRawPrefixCoins
open SigabaNeo Cslib Cslib.Probability.PMF
abbrev W := List Bool
def packet (D : ℕ) (v : W) := v++true::List.replicate (D-v.length) false
def address (D : ℕ) (v : W) := PRF.wordFun (D+1) (packet D v)
def unpad (v : W) := ((v.reverse.dropWhile (!·)).drop 1).reverse

theorem strip (v : W) : ∀ k : ℕ, (List.replicate k false ++ true::v).dropWhile (!·)=true::v
  | 0 => by simp
  | k+1 => by simpa [List.replicate_succ] using strip v k
theorem inverse (D : ℕ) (v : W) (hv : v.length≤D) :
    unpad (PRF.funWord (address D v))=v := by
  have len : (packet D v).length=D+1 := by simp [packet];omega
  have h := PRF.funWord_wordFun (packet D v)
  rw [len] at h
  rw [address,h];simp [unpad,packet,List.append_assoc,strip]

theorem actual (D j : ℕ) (q : W) (hj : j≤D) (hq : D≤q.length) :
    PRF.wordFun (D+1) (MerklePrefixOracle.point D j q)=address D (q.take j) := by
  simp [MerklePrefixOracle.point,address,packet,min_eq_left hj,min_eq_left (hj.trans hq)]

theorem uniform {I : Type} [Fintype I] [DecidableEq I] (D l : ℕ) (prefixWord : I → W)
    (width : ∀ i,(prefixWord i).length≤D) (unique : Function.Injective prefixWord) :
    (uniformOfFintype (PRF.Funs (D+1) l)).map (fun t i => t (address D (prefixWord i)))=
      uniformOfFintype (I → Fin l → Bool) := by
  have inj : Function.Injective (fun i => address D (prefixWord i)) := by
    intro i j eq;apply unique
    have hh:=congrArg (fun v => unpad (PRF.funWord v)) eq
    simpa only [inverse D _ (width _)] using hh
  exact uniformOfFintype_pi_map_comp_embedding (α:=Fin l → Bool) ⟨_,inj⟩
end Foundations.MerkleRawPrefixCoins
