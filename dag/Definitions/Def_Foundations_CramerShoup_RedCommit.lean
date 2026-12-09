import Definitions.Def_Foundations_CramerShoup_RedSeedState
import Definitions.Def_Foundations_CramerShoup_RedTarget

/-! # Tape preparation and key installation for the TCR commitment

The commitment contains the two challenge coordinates. The saved continuation
contains the six secret exponents and the raw group triple. The hash key used
by the simulation is the key returned by the target-collision oracle.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)

def pending (r : CramerShoup.Rest) (α β γ : ℕ) :=
  encodeTuple [secretFields C r,C.P.elt α ++ C.P.elt β ++ C.P.elt γ]

def commitWord (r : CramerShoup.Rest) (α β γ : ℕ) :=
  encodeTuple [encodeTuple [C.P.elt β,C.P.elt γ],pending C r α β γ]

def commitFields : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 9 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 14 3).seq <|
  (Move.copy 15 4).seq <|
  (Move.write 11 14 (by decide)).seq <|
  (Move.write 11 15 (by decide)).seq <|
  (Move.write 1 11 (by decide)).seq <|
  (Move.takeWord 12 5 (by decide) (C.P.width) (by unfold Nb Sz; omega)).seq <|
  (Move.takeWord 12 3 (by decide) (C.P.width) (by unfold Nb Sz; omega)).seq <|
  (Move.takeWord 12 4 (by decide) (C.P.width) (by unfold Nb Sz; omega)).seq <|
  (Move.write 13 9 (by decide)).seq <|
  (Move.write 13 12 (by decide)).seq <|
  (Move.write 1 13 (by decide))

theorem bounded_commitFields : Bounded (fun C _ => (commitFields C).machine C) := by
  apply bounded_route; intro C
  simp only [commitFields,Move.copy,Route.copy,Move.seq,Move.read,Move.write,Move.takeWord,Route.seq,Route.read,Route.write]; decide

def installFields : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 6 3 (by decide)).seq <|
  (Move.takeWord 6 4 (by decide) (6*expFrameLen C) (by unfold expFrameLen Nb Sz W DHM.DHImpl.W; omega)).seq <|
  (Move.write 1 6 (by decide)).seq <|
  (Move.takeWord 1 5 (by decide) (3*C.P.width) (by unfold Nb Sz; omega))

theorem bounded_installFields : Bounded (fun C _ => (installFields C).machine C) := by
  apply bounded_route; intro C
  simp only [installFields,Move.seq,Move.read,Move.write,Move.takeWord,Route.seq,Route.read,Route.write]; decide

theorem run_commitFields (r : CramerShoup.Rest) (α β γ : ℕ) (hs : r.s.length = C.pH.keyLen) :
    ((commitFields C).machine C).run (encodeTuple (coordinateWords C r α β γ [] true)) =
      PMF.pure (commitWord C r α β γ) := by
  have hsz : C.pH.keyLen + C.P.width + 1 ≤ Sz C := by unfold Sz; omega
  have takeElt (i : ℕ) : (C.P.elt i).take C.P.width = C.P.elt i := List.take_of_length_le (length_elt _).le
  rw [Move.run_machine]
  · simp [commitFields,Move.copy,Route.copy,commitWord,pending,coordinateWords,coordinateInput,st,secretFields,
      Move.seq,Move.read,Move.takeWord,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil,
      peel_frame,peel_single,List.append_assoc,takeElt]
  · simp [coordinateWords,coordinateInput,st,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,length_elt,hs,nn,Nb,W,DHM.DHImpl.W]; omega
  · simp [commitFields,Move.copy,Route.copy,coordinateWords,coordinateInput,Move.seq,Move.read,Move.takeWord,Move.write,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,takeElt,st,hs,Nb,ex,length_toBits,length_elt,W,DHM.DHImpl.W] <;> omega

theorem run_installFields (r : CramerShoup.Rest) (α β γ : ℕ) (s : List Bool) (hs : s.length = C.pH.keyLen) :
    ((installFields C).machine C).run (MultiTapeTM.frame s ++ pending C r α β γ) =
      PMF.pure (MultiTapeTM.frame (st C {r with s := s}) ++ (C.P.elt α ++ C.P.elt β ++ C.P.elt γ)) := by
  have hsz : C.pH.keyLen + C.P.width + 1 ≤ Sz C := by unfold Sz; omega
  have ht := length_secretFields C r
  have he : (C.P.elt α ++ C.P.elt β ++ C.P.elt γ).length = 3*C.P.width := by simp [length_elt]; omega
  have ht' := List.take_of_length_le ht.le
  have he' := List.take_of_length_le he.le
  have form : st C {r with s := s} = MultiTapeTM.frame s ++ secretFields C r := rfl
  rw [Move.run_machine]
  · simp [installFields,pending,Move.seq,Move.read,Move.takeWord,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil,
      peel_frame,peel_single,List.append_assoc,form,ht',he',List.append_assoc _ _ _ ▸ he']
  · simp [pending,encodeTuple_cons,encodeTuple_nil,hs,ht,nn,Nb,expFrameLen,W,DHM.DHImpl.W,length_elt]; omega
  · simp [installFields,pending,Move.seq,Move.read,Move.takeWord,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil,
      peel_frame,peel_single,List.append_assoc,hs,Nb,ht,expFrameLen,W,DHM.DHImpl.W,length_elt] <;> omega

noncomputable def prepareCommit (t : ℕ) := (cipherPowerSeed C t).andThenLin ((commitFields C).machine C)

theorem bounded_prepareCommit : Bounded prepareCommit := Bounded.seq bounded_cipherPowerSeed bounded_commitFields

private theorem bindCommit {R : Type} (M N : Machine) (x : List Bool) (μ : PMF R) (D : PMF ℕ)
    (f g : R → ℕ → ℕ → ℕ → List Bool)
    (h : M.run x = μ.bind (fun r => D.bind fun a => D.bind fun b => D.map (f r a b)))
    (hn : ∀ r ∈ μ.support, ∀ a b c, N.run (f r a b c) = PMF.pure (g r a b c)) :
    (M.andThenLin N).run x = μ.bind (fun r => D.bind fun a => D.bind fun b => D.map (g r a b)) := by
  rw [Machine.run_andThenLin,h]
  simp only [PMF.bind_bind,PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  apply congrArg; funext a; apply congrArg; funext b
  rw [← PMF.bind_pure_comp]; apply congrArg; funext c
  exact hn r hr a b c

theorem run_prepareCommit (hv : C.P.Valid) (t : ℕ) (x : List Bool) :
    let D := NumberKit.expSampler C.P.q t
    (prepareCommit C t).run x = (CramerShoup.restLaw C D).bind fun r =>
      D.bind fun α => D.bind fun β => D.map fun γ => commitWord C r α β γ := by
  apply bindCommit (cipherPowerSeed C t) ((commitFields C).machine C) x _ _
    (fun r a b g => encodeTuple (coordinateWords C r a b g [] true)) _ (run_cipherPowerSeed C hv t x)
  intro r hr a b g
  exact run_commitFields C r a b g (rest_bounds C hv t hr).1

noncomputable def finishCommit := ((installFields C).machine C).andThenLin
  ((seedBody C).andThenLin (normCall C (C.h.machine KDF.Alg.eval)))

theorem bounded_finishCommit : Bounded (fun C _ => finishCommit C) :=
  Bounded.seq bounded_installFields (Bounded.seq bounded_seedBody
    (bounded_normCall _ (fun C t => (component_costs C t).2.1)))

theorem replaceKey_support (D : PMF ℕ) (r : CramerShoup.Rest) (s : List Bool)
    (hr : r ∈ (CramerShoup.restLaw C D).support) (hs : s ∈ (uniformWord C.pH.keyLen).support) :
    {r with s := s} ∈ (CramerShoup.restLaw C D).support := by
  simp only [CramerShoup.restLaw,PMF.mem_support_bind_iff,PMF.support_pure,Set.mem_singleton_iff] at hr ⊢
  obtain ⟨_,_,a,ha,b,hb,c,hc,d,hd,e,he,f,hf,rfl⟩ := hr
  exact ⟨s,hs,a,ha,b,hb,c,hc,d,hd,e,he,f,hf,rfl⟩

theorem run_finishCommit (hv : C.P.Valid) (t α β γ : ℕ) (r : CramerShoup.Rest) (s : List Bool)
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support)
    (hs : s ∈ (uniformWord C.pH.keyLen).support) :
    let r' := {r with s := s}
    (finishCommit C).run (MultiTapeTM.frame s ++ pending C r α β γ) =
      (CramerShoup.kReal C r' β γ).map (ddhState C r' α β γ) := by
  intro r'
  have hr' := replaceKey_support C _ r s hr hs
  obtain ⟨hs',ha,hb,hc,hd,he,hf⟩ := rest_bounds C hv t hr'
  have h := run_ddhKey C hv t α β γ r' hr'
  rw [ddhKey,Machine.run_andThenLin] at h
  rw [finishCommit,Machine.run_andThenLin,run_installFields C r α β γ s (BitString.length_of_mem_support_uniformList hs),
    PMF.pure_bind,Machine.run_andThenLin,seedBody,Machine.run_andThenLin,
    run_ddhPublicTail C hv α β γ r' hs' ha hb hc hd he hf,PMF.pure_bind]
  exact h

end Foundations.CSM
