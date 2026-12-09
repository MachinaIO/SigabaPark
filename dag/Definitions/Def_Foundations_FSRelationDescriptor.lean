import Definitions.Def_Foundations_FSConversationPhysical

/-! The Foundations relation descriptor alone does not specify the valid proof
requests. A compiler for an efficient relation needs access to its actual checker. -/
namespace Foundations.FSRelationDescriptor
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming

def relation (accept : Bool) : Relation where
  X := Word
  Y := Word
  encX := Function.Embedding.refl _
  encY := Function.Embedding.refl _
  rel := fun _ _ => accept=true
  desc := []

private theorem dec (w : Word) : decodeBy (Function.Embedding.refl Word) w=some w := by
  classical
  unfold decodeBy
  split
  · rename_i h;congr 1;exact h.choose_spec
  · rename_i h;exact (h ⟨w,rfl⟩).elim

theorem admissibility (b : Bool) (x y : Word) :
    (request (relation b) (encodeTuple [x,y])).isSome=b := by
  have e := CPACipher.decodeArgs_encodeTuple [x,y]
  simp only [List.length_cons,List.length_nil] at e
  cases b <;> simp [request,e,relation,dec]

theorem obstruction : ¬∃ check : Word → Word → PMF Bool, ∀ (R : Relation) (w : Word),
    check R.desc w=PMF.pure (request R w).isSome := by
  rintro ⟨check,h⟩
  let w := encodeTuple [[],[]]
  have a := h (relation true) w
  have b := h (relation false) w
  rw [show (request (relation true) w).isSome=true from admissibility true [] []] at a
  rw [show (request (relation false) w).isSome=false from admissibility false [] []] at b
  have e : PMF.pure true=PMF.pure false := a.symm.trans b
  have := congrArg (fun t : PMF Bool => t true) e
  simpa using this
end Foundations.FSRelationDescriptor
