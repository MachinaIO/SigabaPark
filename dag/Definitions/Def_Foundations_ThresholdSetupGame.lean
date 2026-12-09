import Definitions.Def_Foundations_ThresholdSetupPort

/-! # Setup forwarding on every corruption query, including malformed encodings -/
namespace Foundations.ThresholdSetupPort
open SigabaNeo Cslib Threshold
open GenericThresholdSig (Word)
open GenericThresholdSig.IndexScan (indices scan enc)
open ThresholdSetupPacket (fresh installed outcome table)
open ThresholdSubsetTape (marks)

theorem injective_set : Function.Injective encFinset := by
  intro J L e
  have el := encodeTuple_injective e
  have h := congrArg (List.map List.length) el
  simp [unary,List.map_map,Function.comp_def] at h
  simpa using congrArg List.toFinset h

theorem decode_set_iff (q : Word) (L : Finset ℕ) : decodeSet q=some L ↔ encFinset L=q := by
  classical
  unfold decodeSet
  split
  · next existsSet =>
      have spec := Classical.choose_spec existsSet
      constructor
      · intro h;cases h;exact spec
      · intro h;rw [injective_set (spec.trans h.symm)]
  · next absent => simp [show encFinset L≠q from fun e => absent ⟨_,e⟩]

theorem marked (j : ℕ) (is : List ℕ) : marks j is=[] ↔ j ∉ is := by
  induction is with
  | nil => simp [marks]
  | cons i is ih =>
    by_cases h : i=j
    · subst i;simp [marks]
    · simpa [marks,h,Ne.symm h] using ih

open Classical in
noncomputable def game (n t j : ℕ) (keys : ℕ → Word) (q pk : Word) : Word × Word :=
  match decodeSet q with
  | some L =>
    if IsIndexSet n t L then
      if j∈L then ([],[]) else
        (encodeTuple [pk,pk,encodeTuple ((L.sort (· ≤ ·)).map keys)],installed pk q)
    else ([],fresh pk)
  | none => ([],fresh pk)

theorem reply_game (n t j : ℕ) (keys : ℕ → Word) (q pk : Word) :
    reply n t j keys q pk=game n t j keys q pk := by
  classical
  let z := scan (indices n) q
  by_cases ok : z.2=[] ∧ z.1.length=t
  · obtain ⟨J,hJ,eq⟩ := (GenericThresholdSig.IndexScan.recognizes n t q).mp ok
    have hd := (decode_set_iff q J).mpr eq.symm
    have ze : z.1=J.sort (·≤·) := by
      have h := (GenericThresholdSig.IndexScan.spec (indices n) q).2
      change q=enc z.1++z.2 at h
      rw [ok.1,List.append_nil,eq] at h
      have he := congrArg (List.map List.length) (encodeTuple_injective h)
      simpa [enc,encFinset,unary,List.map_map,Function.comp_def] using he.symm
    have hmark : marks j z.1=[] ↔ j∉J := by simp [marked,ze]
    change outcome q pk z.2 z.1.length t (encodeTuple (z.1.map keys)) (marks j z.1) = _
    by_cases bad : j∈J <;> simp [outcome,ok.1,ok.2,hmark,ze,game,hd,hJ,bad,hJ.2,marked]
  · change outcome q pk z.2 z.1.length t (encodeTuple (z.1.map keys)) (marks j z.1) = _
    rw [outcome,if_neg ok]
    cases hd : decodeSet q with
    | none => simp [game,hd]
    | some L =>
      have h : ¬IsIndexSet n t L := fun hv => ok ((GenericThresholdSig.IndexScan.recognizes n t q).mpr
        ⟨L,hv,((decode_set_iff q L).mp hd).symm⟩)
      simp [game,hd,h]

theorem shares_bound (n b : ℕ) (keys : ℕ → Word) (q : Word) (h : ∀ i ∈ indices n,(keys i).length≤b) :
    (encodeTuple ((scan (indices n) q).1.map keys)).length≤n*(2*b+1) := by
  have sub := (GenericThresholdSig.IndexScan.spec (indices n) q).1
  exact GenericThresholdDec.tuple_bound _ _ _ (by simpa [indices] using sub.length_le)
    (by intro x hx;obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx;exact h i (sub.subset hi))

theorem game_forwards {ops : ℕ} {τ : Type} (O : Fin ops × Word → StateT τ PMF Word)
    (n t b B j : ℕ) (keys : ℕ → Word) (small : ∀ i ∈ indices n,(keys i).length≤b) (fit : b≤B)
    (allFit : n*(2*b+1)≤B) (q pk : Word) (hq : q.length≤B) (hp : pk.length≤B) :
    Relay.FwdRuns O (routine ops n t B j keys) (table q [] (fresh pk))
      (fun u => PMF.pure (table q (game n t j keys q pk).1 (game n t j keys q pk).2,u)) := by
  rw [← reply_game]
  exact forwards O _ _ _ _ _ (fun i hi => (small i hi).trans fit) _ _ hq hp ((shares_bound _ _ _ _ small).trans allFit)

end Foundations.ThresholdSetupPort
