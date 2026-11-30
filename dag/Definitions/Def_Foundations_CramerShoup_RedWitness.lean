import Definitions.Def_Foundations_CramerShoup_RedLocalSelect

/-! # Recording a TCR witness on the private tape

Each decryption query supplies its fixed-length candidate. The first distinct
candidate with the target digest remains available when the adversary halts.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
variable (C : CramerShoup.Comp)

def keepWitness : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.equal 4 5 6).seq <|
  Move.choose 6 (Move.copy 1 3) (Move.copy 1 4)

noncomputable def witnessM := (Carry.onFirst (collisionM C) (nn C)).andThenLin ((keepWitness C).machine C)

theorem bounded_witnessM : Bounded (fun C _ => witnessM C) := by
  apply Bounded.seq (bounded_carry bounded_collisionM) (bounded_route keepWitness ?_)
  intro C; simp only [keepWitness,Move.seq,Move.read,Move.equal,Move.choose,Move.copy,
    Route.seq,Route.read,Route.copy]; decide

noncomputable def recordWitness (s target x old : List Bool) :=
  let m := padPair C x
  if old = [] then
    if CramerShoup.dig C s m = CramerShoup.dig C s target ∧ target ≠ m then m else []
  else old

theorem run_witnessM (s target x old : List Bool) (hs : s.length = C.pH.keyLen)
    (ht : target.length = pairLen C) (ho : old.length ≤ pairLen C) :
    (witnessM C).run (encodeTuple [encodeTuple [s,target,CramerShoup.dig C s target,padPair C x],old]) =
      PMF.pure (recordWitness C s target x old) := by
  let m := padPair C x
  let d := CramerShoup.dig C s target
  let hit := if CramerShoup.dig C s m = d ∧ target ≠ m then m else []
  have hd : d.length ≤ Th C := by
    apply decoded_length _ (encodeTuple [pwH C,s,target])
    have e := CramerShoup.hash_eq_dig C s target
    simp only [TCRHash.hash,out1,Impl.run,PMF.map_comp] at e
    change ((C.hH.machine TCRHash.Alg.hash).run (encodeTuple [pwH C,s,target])).map StreamCipher.dec1 = PMF.pure d at e
    rw [e,PMF.support_pure]; rfl
  have hm : m.length = pairLen C := padPair_length C x
  have hsz : C.pH.keyLen + C.P.width + Th C + 1 ≤ Sz C := by unfold Sz; omega
  have hh : hit.length ≤ pairLen C := by unfold hit; split <;> simp [hm]
  have hpre := run_collisionM C s target d m hs ht hd hm
  change (collisionM C).run _ = PMF.pure hit at hpre
  change (witnessM C).run (encodeTuple [encodeTuple [s,target,d,m],old]) = _
  rw [witnessM,Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by
    simp [encodeTuple_cons,encodeTuple_nil,hs,ht,hm,nn,Nb,pairLen] at *; omega),hpre,PMF.pure_map,PMF.pure_bind]
  change ((keepWitness C).machine C).run (encodeTuple [hit,old]) = _
  rw [Move.run_machine]
  · by_cases he : old = [] <;> simp [keepWitness,Move.seq,Move.read,Move.equal,Move.copy,Move.choose,
      inputStore,encodeTuple_cons,encodeTuple_nil,peel_single,peel_frame,List.append_assoc,hd_cons,
      recordWitness,hit,d,m,he,peel]
  · simp [encodeTuple_cons,encodeTuple_nil,nn,Nb,pairLen] at *; omega
  · simp [keepWitness,Move.seq,Move.read,Move.equal,Move.copy,Move.choose,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_single,peel_frame,List.append_assoc,Nb,pairLen] at * <;> omega

def WinningWitness (s target w : List Bool) : Prop :=
  TCRHash.IsMsg C.pH w ∧ w ≠ target ∧ CramerShoup.dig C s w = CramerShoup.dig C s target

theorem recordWitness_wins (r : CramerShoup.Rest) (β γ : ℕ) (x old : List Bool)
    (hdom : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b]))
    (hprev : old ≠ [] → WinningWitness C r.s (encodeTuple [C.P.elt β,C.P.elt γ]) old)
    (h : old ≠ [] ∨ CramerShoup.Coll C r β γ x) :
    let target := encodeTuple [C.P.elt β,C.P.elt γ]
    WinningWitness C r.s target (recordWitness C r.s target x old) := by
  dsimp only
  by_cases he : old = []
  · have hc := h.resolve_left (not_not_intro he)
    obtain ⟨hm,hn,hd⟩ := candidate_collides C r β γ x hdom hc
    rw [recordWitness,if_pos he,padPair_preserves_collision C r β γ x hc,if_pos ⟨hd,Ne.symm hn⟩]
    exact ⟨hm,hn,hd⟩
  · simpa [recordWitness,he] using hprev he

theorem recordWitness_valid (s target x old : List Bool) (ht : target.length = pairLen C)
    (hm : TCRHash.IsMsg C.pH target) (hprev : old ≠ [] → WinningWitness C s target old) :
    recordWitness C s target x old ≠ [] → WinningWitness C s target (recordWitness C s target x old) := by
  by_cases he : old = []
  · by_cases hh : CramerShoup.dig C s (padPair C x) = CramerShoup.dig C s target ∧ target ≠ padPair C x
    · rw [recordWitness,if_pos he,if_pos hh]
      intro _
      refine ⟨?_,Ne.symm hh.2,hh.1⟩
      change target.length ∈ C.pH.msgLens at hm
      change (padPair C x).length ∈ C.pH.msgLens
      rwa [padPair_length,← ht]
    · simp [recordWitness,he,hh]
  · simpa [recordWitness,he] using hprev

theorem witness_score (s target w : List Bool) (h : WinningWitness C s target w) :
    (if TCRHash.IsMsg C.pH w ∧ w ≠ target then
      (TCRHash.hash C.pH C.hH s target).bind fun h₀ =>
        (TCRHash.hash C.pH C.hH s w).map fun h₁ => decide (h₀ = h₁)
     else PMF.pure false) = PMF.pure true := by
  obtain ⟨hm,hn,hd⟩ := h
  simp [hm,hn,CramerShoup.hash_eq_dig,hd]

end Foundations.CSM
