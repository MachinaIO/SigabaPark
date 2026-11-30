import Definitions.Def_Foundations_GeneralLamportNative

/-! Extraction from the native signature word. Ranking the chosen slot in
the ordered support gives its exact preimage component. For a fresh one-time
forgery the extracted preimage belongs to a slot absent from the answered
query, including the case of no answered queries. -/
namespace Foundations.GeneralLamport.Native
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing

def ordered {n : ℕ} (S : Finset (Fin n)) := (List.finRange n).filter (fun j => decide (j∈S))

theorem select_ordered {α : Type} {n : ℕ} (S : Finset (Fin n)) (t : Fin n → α) :
    select (mask S) (List.ofFn t)=(ordered S).map t := by
  have aux (is : List (Fin n)) : select (is.map fun j => decide (j∈S)) (is.map t) =
      (is.filter fun j => decide (j∈S)).map t := by
    induction is with
    | nil => rfl
    | cons j js ih => by_cases h : j∈S <;> simp [h,select,ih]
  simpa only [mask,ordered,List.ofFn_eq_map] using aux (List.finRange n)

noncomputable def extractWord {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (σ : W) :=
  (Glue.decL σ).getD ((ordered S).idxOf j) []

theorem extracts {n : ℕ} (S : Finset (Fin n)) (w : ℕ) (f : W → W)
    (ys : Fin n → W) (σ : W) (ha : Accepts w f (select (mask S) (List.ofFn ys)) σ)
    (j : Fin n) (hj : j∈S) :
    (extractWord S j σ).length=w ∧ f (extractWord S j σ)=ys j := by
  obtain ⟨ss,rfl,hw,he⟩ := ha
  rw [select_ordered] at he
  have hm : j∈ordered S := by simp [ordered,hj]
  have hi := List.idxOf_lt_length_iff.mpr hm
  have hl : ss.length=(ordered S).length := by simpa using congrArg List.length he
  have hi' : (ordered S).idxOf j < ss.length := hl ▸ hi
  simp only [extractWord,Glue.decL_encodeTuple,List.getD_eq_getElem _ _ hi']
  refine ⟨hw _ (List.getElem_mem ..),?_⟩
  have eq := congrArg (fun xs : List W => xs[(ordered S).idxOf j]?) he
  simp [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',
    List.getElem_idxOf] at eq
  exact eq

theorem fresh_extract (a : Config) (query : Option W) (m σ : W)
    (ys : Fin a.ids.length → W) (hm : Signature.IsMsg a.q m)
    (hq : ∀ q∈query,Signature.IsMsg a.q q) (fresh : query≠some m)
    (ha : Accepts a.p.outLen a.f (select (mask (a.P m)) (List.ofFn ys)) σ) :
    ∃ j∈a.P m,j∉GeneralLamport.revealed a.P query ∧
      (extractWord (a.P m) j σ).length=a.p.outLen ∧ a.f (extractWord (a.P m) j σ)=ys j := by
  have hn : (a.P m \ GeneralLamport.revealed a.P query).Nonempty := by
    cases query with
    | none => simpa [GeneralLamport.revealed] using a.encoder.nonempty m hm
    | some q =>
      apply Finset.sdiff_nonempty.mpr
      exact a.encoder.free m q hm (hq q rfl) (by intro he;subst m;exact fresh rfl)
  obtain ⟨j,hj⟩ := hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
  exact ⟨j,h₁,h₂,extracts _ _ _ _ _ ha _ h₁⟩

end Foundations.GeneralLamport.Native
