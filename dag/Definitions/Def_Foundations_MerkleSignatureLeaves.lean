import Definitions.Def_Foundations_IndexedSignatureTree
import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.IID.Distinct

/-! # Stateless and nonce-based leaf selection for indexed signatures

Boneh–Shoup §§14.6.3–14.6.4. A PRF-derived coin string determines each
non-root node key. A supplied nonce selects the very same signing path as a
sampled leaf. The birthday bound is for independent leaf draws and applies
regardless of the messages signed. -/
namespace Foundations.MerkleSignatureLeaves
open SigabaNeo Cslib.Probability.PMF IndexedSignatureTree
variable {K S W C Seed Coins : Type}

def nodeKey {q : ℕ} (root : K × S) (F : Seed → List (Fin q) → Coins) (gen : Coins → K × S)
    (seed : Seed) : List (Fin q) → K × S
  | [] => root
  | i::rest => gen (F seed (i::rest))

def nonce {q d : ℕ} (key : Node (Fin q) → K × S) (serial : K → W)
    (sign : S → Fin q → W → C) (m : W) (leaf : Fin d → Fin q) :=
  (leaf,signPath key serial sign m [] (List.ofFn leaf))

noncomputable def stateless {q d : ℕ} [NeZero q] (key : Node (Fin q) → K × S)
    (serial : K → W) (sign : S → Fin q → W → C) (m : W) :=
  (uniformOfFintype (Fin d → Fin q)).map (nonce key serial sign m)

theorem honest {q d : ℕ} (key : Node (Fin q) → K × S) (serial : K → W)
    (sign : S → Fin q → W → C) (verify : K → Fin q → W → C → Prop)
    (hc : ∀ v i w, verify (key v).1 i w (sign (key v).2 i w))
    (m : W) (leaf : Fin (d+1) → Fin q) :
    let out := nonce key serial sign m leaf
    check serial verify m (key []).1 (List.ofFn out.1) out.2.1 out.2.2 := by
  simp only [nonce,List.ofFn_succ]
  exact correct key serial sign verify hc m [] (leaf 0) _

theorem random_leaf_collision (q d Q : ℕ) [NeZero q] :
    prob (iid (uniformOfFintype (Fin d → Fin q)) Q) (fun x => ¬Function.Injective x) ≤
      Q.choose 2 / (q:ℝ)^d := by
  have h := iid_not_injective_le_of_mass_le (uniformOfFintype (Fin d → Fin q)) Q
    (bound := ((q:ℝ)^d)⁻¹) (by
      intro x
      simp [uniformOfFintype_apply])
  simpa [prob,div_eq_mul_inv] using h

end Foundations.MerkleSignatureLeaves
