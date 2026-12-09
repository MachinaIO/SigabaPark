import Definitions.Def_Foundations_MerklePuzzleAdaptive

/-! # Plaintext symmetry of Merkle puzzles in the full ideal-cipher transcript

Alice's secret blocks are uniform and independent of the ideal cipher and
the puzzle keys. A permutation of plaintexts that fixes zero, the puzzle
labels, and all plaintext coordinates in a given bidirectional query log
preserves that complete view when it is also applied to the secret blocks.
The public ciphertexts are held fixed by precomposing each ideal permutation
with the inverse plaintext permutation.
-/
namespace Foundations.MerklePuzzleSecretView
open MerklePuzzle MerklePuzzleTranscript MerklePuzzleAdaptive PermutationDomains
abbrev Sample (K M I : Type) := World K M I × (I → M)

def changeBlocks {K M I : Type} (e : Equiv.Perm M) : Equiv.Perm (Sample K M I) where
  toFun s := ((fun k => e.symm.trans (s.1.1 k),s.1.2),fun i => e (s.2 i))
  invFun s := ((fun k => e.trans (s.1.1 k),s.1.2),fun i => e.symm (s.2 i))
  left_inv s := by
    refine Prod.ext ?_ ?_
    · refine Prod.ext ?_ rfl
      funext k; ext m; simp
    · funext i; simp
  right_inv s := by
    refine Prod.ext ?_ ?_
    · refine Prod.ext ?_ rfl
      funext k; ext m; simp
    · funext i; simp

theorem same_puzzles {K M I : Type} (e : Equiv.Perm M) (zero : M) (label : I → M)
    (perm : Equiv.Perm I) (s : Sample K M I) (hz : e zero=zero) (hl : ∀ i, e (label i)=label i) :
    puzzles zero label ((changeBlocks e s).2) perm (changeBlocks e s).1 =
      puzzles zero label s.2 perm s.1 := by
  have h0 : e.symm zero=zero := (e.symm_apply_eq).2 hz.symm
  have h1 (i : I) : e.symm (label i)=label i := (e.symm_apply_eq).2 (hl i).symm
  funext i
  simp [puzzles,publicPuzzle,puzzle,changeBlocks,h0,h1]

theorem same_public {K M I : Type} [Fintype K] [DecidableEq M] (e : Equiv.Perm M) (zero : M)
    (label : I → M) (perm : Equiv.Perm I) (j : I) (s : Sample K M I)
    (hz : e zero=zero) (hl : ∀ i, e (label i)=label i) :
    transcript zero label ((changeBlocks e s).2) perm j (changeBlocks e s).1 =
      transcript zero label s.2 perm j s.1 := by
  unfold transcript
  rw [same_puzzles e zero label perm s hz hl]
  dsimp only
  refine Prod.ext ?_ ?_
  · rfl
  let p := puzzles zero label s.2 perm s.1 j
  have he : candidates (changeBlocks e s).1.1 zero p.2.2 = candidates s.1.1 zero p.2.2 := by
    ext k
    simp only [candidates,Finset.mem_filter,Finset.mem_univ,true_and]
    change (e ((s.1.1 k).symm p.2.2) = zero) ↔ _
    rw [← hz,Equiv.apply_eq_iff_eq,hz]
  unfold bob
  change (match (candidates (changeBlocks e s).1.1 zero p.2.2).val.toList with
    | [k] => some (((changeBlocks e s).1.1 k).symm p.2.1, ((changeBlocks e s).1.1 k).symm p.1)
    | _ => none).map Prod.fst = _
  rw [he]
  change _ = (match (candidates s.1.1 zero p.2.2).val.toList with
    | [k] => some ((s.1.1 k).symm p.2.1, (s.1.1 k).symm p.1)
    | _ => none).map Prod.fst
  split
  next k eq =>
    have mem : s.1.2 (perm j) ∈ candidates s.1.1 zero p.2.2 := by
      simp [p,puzzles,publicPuzzle,puzzle,candidates]
    have one := Multiset.toList_eq_singleton_iff.mp eq
    change _ ∈ (candidates s.1.1 zero p.2.2).val at mem
    have hk : s.1.2 (perm j) = k := by simpa [one] using mem
    subst k
    simp [changeBlocks,p,puzzles,publicPuzzle,puzzle,hl]
  next => rfl

theorem fixed_log {K M : Type} (e : Equiv.Perm M) (E : Tables K M) (ask : Ask K M)
    (q : ℕ) (hf : ∀ z ∈ log ask E q, e z.2.1=z.2.1) :
    log ask (fun k => e.symm.trans (E k)) q = log ask E q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have sub : ∀ z ∈ log ask E q, z ∈ log ask E (q+1) := by
      intro z hz; simp only [log]; split
      · exact hz
      · exact List.mem_cons_of_mem _ hz
    have prev := ih (fun z hz => hf z (sub z hz))
    simp only [log,prev]
    split
    · rfl
    · rename_i a ha
      obtain ⟨k,d,m⟩ := a
      have mem : step E (k,d,m) ∈ log ask E (q+1) := by simp [log,ha]
      have fix := hf _ mem
      cases d
      · change e m=m at fix
        have inv := (e.symm_apply_eq).2 fix.symm
        simp [step,inv]
      · simpa [step] using congrArg (fun x => (k,x,m)::log ask E q) fix

noncomputable def obs {K M I : Type} [Fintype K] [DecidableEq M] (zero : M) (label : I → M)
    (perm : Equiv.Perm I) (j : I) (ask : Public I M → Ask K M) (q : ℕ) (s : Sample K M I) :=
  view zero label s.2 perm j ask q s.1

theorem same_view {K M I : Type} [Fintype K] [DecidableEq M] (e : Equiv.Perm M)
    (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I) (ask : Public I M → Ask K M)
    (q : ℕ) (s : Sample K M I) (hz : e zero=zero) (hl : ∀ i, e (label i)=label i)
    (hf : ∀ z ∈ (obs zero label perm j ask q s).2, e z.2.1=z.2.1) :
    obs zero label perm j ask q (changeBlocks e s) = obs zero label perm j ask q s := by
  unfold obs view
  rw [same_public e zero label perm j s hz hl]
  exact Prod.ext rfl (fixed_log _ _ _ _ hf)

end Foundations.MerklePuzzleSecretView

namespace Foundations.MerklePuzzleSecretView
open MerklePuzzleTranscript MerklePuzzleAdaptive PermutationDomains

def Unseen {K M I : Type} (zero : M) (label : I → M) (v : View K I M) (m : M) : Prop :=
  zero ≠ m ∧ (∀ i, label i ≠ m) ∧ ∀ z ∈ v.2, z.2.1 ≠ m

theorem equal_mass {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
    [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]
    (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (q : ℕ) (v : View K I M) (a b : M)
    (ha : Unseen zero label v a) (hb : Unseen zero label v b) :
    let D := Cslib.Probability.PMF.uniformOfFintype (Sample K M I)
    let look := obs zero label perm j ask q
    D.toOuterMeasure {w | look w=v ∧ w.2 (perm j)=a} =
      D.toOuterMeasure {w | look w=v ∧ w.2 (perm j)=b} := by
  classical
  intro D look
  let e := Equiv.swap a b
  let f : Equiv.Perm (Sample K M I) := changeBlocks e
  have stay (w : Sample K M I) (hw : look w=v) : look (f w)=v := by
    refine (same_view e zero label perm j ask q w (Equiv.swap_apply_of_ne_of_ne ha.1 hb.1)
      (fun i => Equiv.swap_apply_of_ne_of_ne (ha.2.1 i) (hb.2.1 i)) ?_).trans hw
    intro z hz
    change z ∈ (look w).2 at hz
    rw [hw] at hz
    exact Equiv.swap_apply_of_ne_of_ne (ha.2.2 z hz) (hb.2.2 z hz)
  have rev (w : Sample K M I) : f (f w) = w := by
    refine Prod.ext ?_ ?_
    · refine Prod.ext ?_ rfl
      funext k; ext m; simp [f,changeBlocks,e]
    · funext i; simp [f,changeBlocks,e]
  have equiv (w : Sample K M I) : look (f w)=v ↔ look w=v :=
    ⟨fun h => rev w ▸ stay (f w) h,stay w⟩
  have law : D.map f = D := Cslib.Probability.PMF.uniformOfFintype_map_equiv f
  conv_rhs => rw [← law,PMF.toOuterMeasure_map_apply]
  apply congrArg D.toOuterMeasure
  ext w
  change (look w=v ∧ w.2 (perm j)=a) ↔ (look (f w)=v ∧ e (w.2 (perm j))=b)
  rw [equiv,← e.apply_symm_apply b,Equiv.apply_eq_iff_eq]
  simp [e]

theorem sum_fibres_le {Ω X M : Type} (D : PMF Ω) (look : Ω → X) (secret : Ω → M)
    (v : X) (T : Finset M) (a : M)
    (eq : ∀ b ∈ T, D.toOuterMeasure {w | look w=v ∧ secret w=a} =
       D.toOuterMeasure {w | look w=v ∧ secret w=b}) :
    T.card * D.toOuterMeasure {w | look w=v ∧ secret w=a} ≤ D.toOuterMeasure {w | look w=v} := by
  classical
  let code (w : Ω) := if look w=v then some (secret w) else none
  let μ := D.map code
  have mass (b : M) : μ (some b) = D.toOuterMeasure {w | look w=v ∧ secret w=b} := by
    rw [← PMF.toOuterMeasure_apply_singleton]; dsimp only [μ]; rw [PMF.toOuterMeasure_map_apply]
    apply congrArg D.toOuterMeasure
    ext w
    by_cases h : look w=v <;> simp [code,h]
  let emb : M ↪ Option M := ⟨some,Option.some_injective M⟩
  calc
    _ = ∑ b ∈ T, μ (some b) := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_congr rfl fun b hb => (eq b hb).trans (mass b).symm
    _ = μ.toOuterMeasure (T.map emb) := by rw [PMF.toOuterMeasure_apply_finset]; simp [emb]
    _ ≤ _ := by
      dsimp only [μ]; rw [PMF.toOuterMeasure_map_apply]
      apply D.toOuterMeasure_mono
      intro w hw
      change look w=v
      have h : code w ∈ T.map emb := hw.1
      by_contra hh
      simpa [code,emb,hh] using h

end Foundations.MerklePuzzleSecretView

namespace Foundations.MerklePuzzleSecretView
open MerklePuzzleTranscript MerklePuzzleAdaptive PermutationDomains

def exposed {K M I : Type} [DecidableEq M] [Fintype I] (zero : M) (label : I → M) (v : View K I M) :=
  insert zero (Finset.univ.image label ∪ (v.2.map (fun z => z.2.1)).toFinset)

theorem unexposed {K M I : Type} [DecidableEq M] [Fintype I] (zero : M) (label : I → M)
    (v : View K I M) (b : M) : b ∉ exposed zero label v ↔ Unseen zero label v b := by
  classical
  simp [exposed,Unseen,eq_comm]
  aesop

theorem unseen_card {K M I : Type} [Fintype M] [DecidableEq M] [Fintype I]
    (zero : M) (label : I → M) (v : View K I M) :
    Fintype.card M - (1+Fintype.card I+v.2.length) ≤ (exposed zero label v)ᶜ.card := by
  have h := Finset.card_insert_le zero (Finset.univ.image label ∪ (v.2.map (fun z => z.2.1)).toFinset)
  have u := Finset.card_union_le (Finset.univ.image label) (v.2.map (fun z => z.2.1)).toFinset
  have m := Finset.card_image_le (f := label) (s := Finset.univ)
  have l := List.toFinset_card_le (v.2.map (fun z => z.2.1))
  rw [Finset.card_compl]
  unfold exposed
  simp only [Finset.card_univ,List.length_map] at m l
  omega

end Foundations.MerklePuzzleSecretView
