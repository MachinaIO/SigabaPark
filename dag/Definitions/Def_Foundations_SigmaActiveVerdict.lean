import Definitions.Def_Foundations_SigmaActiveFrozen
/-! # Public verifier transitions after begin
The challenge is sampled on the first open. A malformed finish preserves the
pending verifier. A canonical finish consumes it and returns its native verdict. -/
namespace Foundations.SigmaActiveVerdict
open SigabaNeo Cslib Turing SchnorrID SigmaNativeFinalResume SigmaActiveFiveGame
open SigmaActiveFrozen (next)
abbrev Word := List Bool
abbrev Q := Fin 5 × Word
abbrev Check (h : ℕ) := Word → Chal h → Word → Bool
def scored {h : ℕ} (check : Check h) (s : Session (Chal h)) : Bool :=
  s.opened.any fun a => s.response.any (check a.1 a.2)
def state {h : ℕ} (keep : Word → Word) (check : Check h) (s : Session (Chal h)) : ID.GameState :=
  match s.opened with
  | none => SigmaActivePhase.after
  | some (t,c) => ⟨true,[],[if s.response.isNone then some (vstOf (keep t) (List.ofFn c),true) else none],1,scored check s⟩

theorem score {h : ℕ} (keep : Word → Word) (check : Check h) (s : Session (Chal h)) :
    (state keep check s).won=scored check s := by cases s with | mk o r => cases o <;> rfl

theorem first (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) {h : ℕ} (keep : Word → Word)
    (check : Check h) (G : Word → Word → Word → Prop) (laws : IDDirectBridge.Laws p I h vk keep G) (w : Word) :
    active p I vk sk (3,w) SigmaActivePhase.after=(Probability.PMF.uniformOfFintype (Chal h)).map
      fun c => (encodeTuple [unary 0,List.ofFn c],state keep check ⟨some (w,c),none⟩) := by
  change (ID.verify1 p I vk w).map _=_
  rw [laws.verify1,uniformWord_eq,PMF.map_comp,PMF.map_comp]
  rfl

private theorem finish (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) {h : ℕ} (keep : Word → Word)
    (check : Check h) (G : Word → Word → Word → Prop) (laws : IDDirectBridge.Laws p I h vk keep G)
    (law : ∀ t c z, check t c z=true ↔ G t (List.ofFn c) z)
    (w t : Word) (c : Chal h) (r : Option Word) :
    let s : Session (Chal h) := ⟨some (t,c),r⟩
    let a := next List.ofFn check c (4,w) s
    active p I vk sk (4,w) (state keep check s)=PMF.pure (a.1,state keep check a.2) := by
  intro s a
  change odir p I vk sk (2,w) (state keep check s)=_
  rw [odir_two]
  dsimp only [a,s]
  cases r with
  | some z =>
    simp only [state,next,scored,Option.isNone_some,Option.any_some]
    generalize hd : decodeArgs 2 w = v
    rcases v with _|⟨_|⟨i,_|⟨u,_|⟨_,_⟩⟩⟩⟩ <;> try rfl
    cases hj : ID.decodeIndex i with
    | none => simp [hj]
    | some j => cases j <;> simp [hj,List.getD]
  | none =>
    simp only [state,next,scored,finZ]
    generalize hd : decodeArgs 2 w = v
    rcases v with _|⟨_|⟨i,_|⟨z,_|⟨_,_⟩⟩⟩⟩ <;> try rfl
    cases hj : ID.decodeIndex i with
    | none => simp [hj]
    | some j =>
      cases j with
      | succ j => simp [hj,List.getD]
      | zero =>
        simp only [hj,List.getD_cons_zero,Option.isNone_none,ite_true]
        apply map_eq_pure_of_const
        intro b hb
        have hit : (b == encBit true)=check t c z := by
          apply Bool.eq_iff_iff.mpr
          simpa only [beq_iff_eq] using (laws.verify2 t (List.ofFn c) z (List.length_ofFn) b hb).trans (law t c z).symm
        simp [hit,state,scored]

theorem occupied (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) {h : ℕ} (keep : Word → Word)
    (check : Check h) (G : Word → Word → Word → Prop) (laws : IDDirectBridge.Laws p I h vk keep G)
    (law : ∀ t c z,check t c z=true ↔ G t (List.ofFn c) z)
    (q : Q) (t : Word) (c : Chal h) (r : Option Word) :
    let s : Session (Chal h) := ⟨some (t,c),r⟩
    let a := next List.ofFn check c q s
    active p I vk sk q (state keep check s)=PMF.pure (a.1,state keep check a.2) := by
  obtain ⟨j,w⟩ := q
  fin_cases j <;> first | exact finish p I vk sk keep check G laws law w t c r | rfl

theorem unopened (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) (q : Q) (no : q.1≠3) :
    active p I vk sk q SigmaActivePhase.after=PMF.pure ([],SigmaActivePhase.after) := by
  obtain ⟨j,w⟩ := q
  fin_cases j <;> first | rfl | contradiction | skip
  change odir p I vk sk (2,w) _=_
  rw [odir_two]
  generalize decodeArgs 2 w = ds
  rcases ds with _|⟨_|⟨i,_|⟨z,_|⟨_,_⟩⟩⟩⟩ <;> try rfl
  cases hi : ID.decodeIndex i <;> simp [hi,SigmaActivePhase.after,List.getD]
end Foundations.SigmaActiveVerdict
