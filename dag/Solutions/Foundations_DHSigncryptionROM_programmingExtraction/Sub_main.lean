import Definitions.Def_Foundations_DHSigncryptionROM

open Foundations SigabaNeo ROM DLog DHSigncryptionROM

/-- For a fixed DH challenge in the random-oracle model, the programming gap is at most the probability of extracting its shared group element from the public log using the receiver-side decision oracle. This applies to the static or ephemeral secret slot with no query-count loss. The displayed machine cost is for deriving the key from the framed coordinate. -/
theorem solution (h : ROM.Params) (G : GroupDesc)
    (inj : Function.Injective (fun j : G.Exp => G.elt j.val)) (a : G.Exp) (b : ℕ)
    (pre post : List Word) (y input : Word) (A : Machine 1)
    (valid : (encodeTuple (pre ++ shared G a.val b :: post)).length ≤ h.maxInput) :
    let x := encodeTuple (pre ++ shared G a.val b :: post)
    ROMKDF.cost (ROMHashImpl.kdf h) = ROMHashImpl.kdfCap h + 2*h.outLen + 1298 ∧
    |(((A.runWith (fun q => ROM.hash h true q.2) input empty).map Prod.fst) [true]).toReal -
      (((A.runWith (fun q => ROM.hash h true q.2) input
        (program (record false empty x) x y)).map Prod.fst) [true]).toReal| ≤
      prob (A.runWith (fun q => ROM.hash h true q.2) input empty) (fun r =>
        extract G (G.elt a.val) b (pre.length+1+post.length) pre.length r.2.publicLog =
          some (shared G a.val b)) := by
  refine ⟨ROMHashImpl.kdf_cost h,(programming_difference h _ y input valid A).trans ?_⟩
  exact Signature.prob_mono _ (fun r hit => extract_hit G inj a b pre post r.2.publicLog hit)
