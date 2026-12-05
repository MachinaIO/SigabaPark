import Definitions.Def_Foundations_CramerShoup_Reductions

/-! # Extracting a winning TCR output from a collision query

The commitment consists of the two framed group elements. On the first
colliding decryption query the wrapper can return the two corresponding group
fields. The tag and symmetric ciphertext do not enter the hash comparison.
-/
namespace Foundations.CSM
open SigabaNeo Cslib CramerShoup

theorem target_commit (C : Comp) (β γ : ℕ) (hβ : β < C.P.q) (hγ : γ < C.P.q)
    (hdom : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b])) :
    let target := encodeTuple [C.P.elt β,C.P.elt γ]
    TCRHash.tcrOracle C.pH (0,target) none =
      (uniformWord C.pH.keyLen).map (fun s => (s,some (target,s))) := by
  simp [TCRHash.tcrOracle,hdom _ _ hβ hγ]

theorem collision_fields (C : Comp) (r : Rest) (β γ : ℕ) (x : List Bool)
    (hdom : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b]))
    (h : Coll C r β γ x) :
    let target := encodeTuple [C.P.elt β,C.P.elt γ]
    ∃ v w tag c, decodeArgs 4 x = some [v,w,tag,c] ∧
      (if TCRHash.IsMsg C.pH (encodeTuple [v,w]) ∧ encodeTuple [v,w] ≠ target then
        (TCRHash.hash C.pH C.hH r.s target).bind fun h₀ =>
          (TCRHash.hash C.pH C.hH r.s (encodeTuple [v,w])).map fun h₁ => decide (h₀ = h₁)
       else PMF.pure false) = PMF.pure true := by
  dsimp only
  obtain ⟨v,w,tag,c,hd,⟨a,ha,rfl⟩,⟨d,hd',rfl⟩,hne,he⟩ := h
  refine ⟨_,_,tag,c,hd,?_⟩
  have hn : encodeTuple [C.P.elt a,C.P.elt d] ≠ encodeTuple [C.P.elt β,C.P.elt γ] := by
    intro h
    obtain ⟨hv,hw⟩ : C.P.elt a = C.P.elt β ∧ C.P.elt d = C.P.elt γ := by
      simpa using encodeTuple_injective h
    exact hne (Prod.ext hv hw)
  simp [hdom a d ha hd',hn,hash_eq_dig,he]

end Foundations.CSM
