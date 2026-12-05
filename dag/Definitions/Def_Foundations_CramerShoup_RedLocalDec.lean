import Definitions.Def_Foundations_CramerShoup_RedLocalPrep
import Definitions.Def_Foundations_CramerShoup_RedLocalRule

/-! # The complete local decryption machine of the KDF and cipher reductions

The machine scans a ciphertext, canonicalizes both group fields, runs the line
and collision tests, and executes decryption on the selected input. A dispatcher
can supply at most one bit beyond the ciphertext bound, with the exact game law
even for an arbitrarily long original query.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable (C : CramerShoup.Comp)

noncomputable def localPrepare := ((localFields C).machine C).andThenLin ((canonM C).andThenLin
  (((localSwap C).machine C).andThenLin ((canonM C).andThenLin ((localLineArgs C).machine C))))

theorem bounded_localPrepare : Bounded (fun C _ => localPrepare C) := by
  apply Bounded.seq bounded_localFields (Bounded.seq bounded_canon (Bounded.seq _ (Bounded.seq bounded_canon bounded_localLineArgs)))
  exact ⟨KMX,4, fun C t => Route.cost C t _ (by change 8+(8+(5+(5+128))) ≤ 1000; decide)⟩

noncomputable def localDecM := (localPrepare C).andThenLin ((localScreen C).andThenLin (decryptM C))

theorem bounded_localDecM : Bounded (fun C _ => localDecM C) :=
  Bounded.seq bounded_localPrepare (Bounded.seq bounded_localScreen bounded_decryptM)

def lineArg (α : ℕ) (x : List Bool) := encodeTuple [DV C x,DW C x,ex C α]

theorem run_localPrepare (hv : C.P.Valid) (r : CramerShoup.Rest) (α : ℕ) (target dig x : List Bool)
    (hs : r.s.length = C.pH.keyLen) (ht : target.length = pairLen C) (hd : dig.length ≤ Th C)
    (hx : x.length ≤ ciphertextBound C+1) :
    (localPrepare C).run (encodeTuple [ex C α,st C r,target,dig,x]) =
      PMF.pure (encodeTuple (lineArg C α x :: localSaved C r target dig x)) := by
  have hw := width_le_Sz C
  have hc : C.ctLen + C.P.width + 1 ≤ Sz C := by unfold Sz; omega
  have raw := raw_lengths C x
  have rv : (rawV C x).length < Nb C := by unfold Nb; unfold ciphertextBound at hx; omega
  have rw' : (rawW C x).length < Nb C := by unfold Nb; unfold ciphertextBound at hx; omega
  have cv : (DV C x).length = C.P.width := canon_length C _
  have cw : (DW C x).length = C.P.width := canon_length C _
  have fit := localSaved_bounds C r target dig x hs ht hd hx
  have h1 := fit (collisionArg C r.s target dig x) (by simp [localSaved])
  have h2 := fit (decInput C r x) (by simp [localSaved])
  have h3 := fit (decInput C r []) (by simp [localSaved])
  have hlen (a b : List Bool) (ha : a.length < Nb C) (hb : b.length < Nb C) :
      (encodeTuple (a::b::ex C α::localSaved C r target dig x)).length ≤ nn C := by
    simp [localSaved,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,W,DHM.DHImpl.W,nn,Nb] at *; omega
  have cw' : (DW C x).length < Nb C := by unfold Nb; omega
  rw [localPrepare,Machine.run_andThenLin,run_localFields C r α target dig x hs ht hd hx,PMF.pure_bind,
    Machine.run_andThenLin,run_canonM C hv _ _ rw' (hlen _ _ rw' rv),PMF.pure_bind,
    Machine.run_andThenLin,← show DW C x = canon C (rawW C x) from rfl,run_localSwap C _ _ _ cw' rv (hlen _ _ cw' rv),PMF.pure_bind,
    Machine.run_andThenLin,run_canonM C hv _ _ rv (hlen _ _ rv cw'),PMF.pure_bind]
  exact run_localLineArgs C _ _ _ _ _ _ cv cw (length_toBits _ _) h1 h2 h3

theorem run_localDecM (hv : C.P.Valid) (t α β γ : ℕ) (ha : α < C.P.q) (r : CramerShoup.Rest)
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support) (x : List Bool)
    (hx : x.length ≤ ciphertextBound C+1) :
    let target := encodeTuple [C.P.elt β,C.P.elt γ]
    (localDecM C).run (encodeTuple [ex C α,st C r,target,CramerShoup.dig C r.s target,x]) =
      (CramerShoup.dqL C α r β γ x).map (fun a => encodeTuple [a]) := by
  classical
  intro target
  let dig := CramerShoup.dig C r.s target
  let cand := padPair C x
  let go := decide (powerWord C (C.P.elt 0) (DV C x) (ex C α) = DW C x)
  let hit := if CramerShoup.dig C r.s cand = dig ∧ target ≠ cand then cand else []
  have hs := (rest_bounds C hv t hr).1
  have ht : target.length = pairLen C := by simp [target,pairLen,encodeTuple_cons,encodeTuple_nil,length_elt]; omega
  have hd : dig.length ≤ Th C := digest_length C r.s _ _
  have hc : cand.length = pairLen C := padPair_length C x
  have hn : cand ≠ [] := by intro he; simp [he,pairLen] at hc
  have hline : (lineM C).run (lineArg C α x) = PMF.pure [go] :=
    run_lineM_words C hv _ _ _ (residue_canon C hv _) (residue_canon C hv _)
  have htest : (collisionM C).run (collisionArg C r.s target dig x) = PMF.pure hit :=
    run_collisionM C _ _ _ _ hs ht hd hc
  have fit := localSaved_bounds C r target dig x hs ht hd hx
  have h1 := fit (collisionArg C r.s target dig x) (by simp [localSaved])
  have h2 := fit (decInput C r x) (by simp [localSaved])
  have h3 := fit (decInput C r []) (by simp [localSaved])
  have hw := width_le_Sz C
  have hh : hit.length < Nb C := by unfold hit; split <;> simp [hc,pairLen,Nb] <;> omega
  have hl : (lineArg C α x).length < Nb C := by
    simp [lineArg,DV,DW,canon_length,ex,length_toBits,encodeTuple_cons,encodeTuple_nil,Nb,W,DHM.DHImpl.W]; omega
  have screen := run_localScreen C _ _ _ _ hit go hline htest hl h1 h2 h3 hh
  change (localScreen C).run (encodeTuple (lineArg C α x :: localSaved C r target dig x)) = _ at screen
  have decideLaw := dqL_of_screen C hv α β γ t ha r hr x (!decide (go = true ∧ hit = [])) (by
    intro hg
    have coll := coll_gate C hv β γ r x hg
    dsimp only at coll
    rw [offL_gate C hv _ ha _ _ hg,coll]
    by_cases h : CramerShoup.dig C r.s cand = dig ∧ target ≠ cand <;>
      by_cases l : powerWord C (C.P.elt 0) (DV C x) (ex C α) = DW C x <;>
      simp_all [go,hit,cand,dig,target,and_comm])
  rw [localDecM,Machine.run_andThenLin,run_localPrepare C hv _ _ target dig _ hs ht hd hx,PMF.pure_bind,
    Machine.run_andThenLin,screen,PMF.pure_bind,← decideLaw]
  by_cases h : go = true ∧ hit = []
  · simpa [h] using run_decryptM C hv t r hr x
  · simpa [h,dec_empty] using run_decryptM C hv t r hr []

theorem run_localDecM_clipped (hv : C.P.Valid) (t α β γ : ℕ) (ha : α < C.P.q)
    (r : CramerShoup.Rest) (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support)
    (x : List Bool) :
    let target := encodeTuple [C.P.elt β,C.P.elt γ]
    (localDecM C).run (encodeTuple [ex C α,st C r,target,CramerShoup.dig C r.s target,
      x.take (ciphertextBound C+1)]) =
      (CramerShoup.dqL C α r β γ x).map (fun a => encodeTuple [a]) := by
  simpa only [dqL_take C hv] using
    run_localDecM C hv t α β γ ha r hr (x.take (ciphertextBound C+1)) (by simp)

end Foundations.CSM
