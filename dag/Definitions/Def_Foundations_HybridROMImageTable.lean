import Definitions.Def_Foundations_ROM
/-! # Renaming the hidden key coordinates of hybrid decryption
A native client may interleave public and private lookups and rejected
requests. In the image-indexed simulation the lazy table and both logs use
the renamed coordinates. The client sees the same answers at every step,
including repeated decryption and public lookups in either order. -/
namespace Foundations.HybridROMImageTable
open SigabaNeo Cslib ROM

def rename (f : Word → Word) (s : ROM.State) : ROM.State where
  table := s.table.map (Prod.map f id)
  schemeLog := s.schemeLog.map f
  publicLog := s.publicLog.map f

theorem lookup (f : Word ↪ Word) (l : List (Word × Word)) (x : Word) :
    (l.map (Prod.map f id)).lookup (f x)=l.lookup x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a,v⟩ := a
    by_cases eq : x=a
    · subst a;simp [List.lookup]
    · simp [List.lookup,beq_eq_false_iff_ne.mpr eq,beq_eq_false_iff_ne.mpr (f.injective.ne eq),ih]

private theorem rec_eq (f : Word → Word) (b : Bool) (s : ROM.State) (x : Word) :
    rename f (record b s x)=record b (rename f s) (f x) := by cases b <;> rfl

theorem hash_eq (p r : ROM.Params) (f : Word ↪ Word) (width : p.outLen=r.outLen)
    (b : Bool) (x : Word) (s : ROM.State)
    (cap : x.length≤p.maxInput ↔ (f x).length≤r.maxInput) :
    (hash p b x s).map (Prod.map id (rename f))=hash r b (f x) (rename f s) := by
  by_cases h : x.length≤p.maxInput
  · cases old : s.table.lookup x with
    | none =>
      have hv : (rename f s).table.lookup (f x)=none := (lookup f s.table x).trans old
      rw [hash_fresh _ _ _ _ h old,hash_fresh _ _ _ _ (cap.mp h) hv,PMF.map_comp,width]
      apply congrArg (fun g => (uniformWord r.outLen).map g)
      funext v
      change (_,program (rename f (record b s x)) (f x) v)=_
      rw [rec_eq];rfl
    | some v =>
      have hv : (rename f s).table.lookup (f x)=some v := (lookup f s.table x).trans old
      rw [hash_hit _ _ _ _ _ h old,hash_hit _ _ _ _ _ (cap.mp h) hv,PMF.pure_map]
      simp [Prod.map,rec_eq]
  · have hh := mt cap.mpr h
    simp [ROM.hash,h,hh,Prod.map,rec_eq]

noncomputable def answer (p : ROM.Params) (addr : Option (Bool × Word)) : ROM.Game Word :=
  match addr with
  | none => pure []
  | some (b,x) => hash p b x

/-- The right-hand resolver receives the original raw request. It can
compute a public image or use its image/decision oracle independently
of the inverse-based resolver on the left. -/
theorem adaptive {ops : ℕ} (A : Machine ops) (p r : ROM.Params) (f : Word ↪ Word)
    (width : p.outLen=r.outLen) (left right : Fin ops × Word → Option (Bool × Word))
    (same : ∀ q,right q=(left q).map (Prod.map id f))
    (cap : ∀ q b x,left q=some (b,x) → (x.length≤p.maxInput ↔ (f x).length≤r.maxInput))
    (input : Word) :
    (A.runWith (fun q => answer p (left q)) input ROM.empty).map (Prod.map id (rename f))=
      A.runWith (fun q => answer r (right q)) input ROM.empty := by
  apply ProbOracleComp.runWith_map_state (fun q => answer p (left q))
    (fun q => answer r (right q)) (rename f) _ (A.machine.runOracle A.time input) ROM.empty
  intro q s
  rw [same]
  cases h : left q with
  | none => exact PMF.pure_map _ _
  | some v =>
    obtain ⟨b,x⟩ := v
    exact hash_eq p r f width b x s (cap q b x h)
/-- Keep all off-domain public bitstrings in a second namespace. They
still receive ordinary random answers, including malformed DH tuples. -/
def splitCode (valid : Word → Bool) (F : Word → Word)
    (inj : ∀ x y,valid x=true → valid y=true → F x=F y → x=y) : Word ↪ Word where
  toFun x := if valid x then true::F x else false::x
  inj' := by
    intro x y eq
    cases hx : valid x <;> cases hy : valid y <;> simp [hx,hy] at eq
    · exact eq
    · exact inj x y hx hy eq

@[simp] theorem split_apply (valid : Word → Bool) (F : Word → Word)
    (inj : ∀ x y,valid x=true → valid y=true → F x=F y → x=y) (x : Word) :
    splitCode valid F inj x=(if valid x then true::F x else false::x) := rfl

def original (inverse : Word → Word) (image : Word → Bool) (q : Fin 2 × Word) :=
  if q.1=0 then some (true,q.2) else
    if image q.2 then some (false,inverse q.2) else none

def simulator (valid : Word → Bool) (F : Word → Word) (image : Word → Bool) (q : Fin 2 × Word) :=
  if q.1=0 then some (true,if valid q.2 then true::F q.2 else false::q.2) else
    if image q.2 then some (false,true::q.2) else none

theorem addresses (valid image : Word → Bool) (F inverse : Word → Word)
    (inj : ∀ x y,valid x=true → valid y=true → F x=F y → x=y)
    (ok : ∀ y,image y=true → valid (inverse y)=true ∧ F (inverse y)=y)
    (q : Fin 2 × Word) : simulator valid F image q =
      (original inverse image q).map (Prod.map id (splitCode valid F inj)) := by
  by_cases ch : q.1=0
  · simp [simulator,original,ch]
  · cases hi : image q.2 with
    | false => simp [simulator,original,ch,hi]
    | true => obtain ⟨v,e⟩ := ok _ hi
              simp [simulator,original,ch,hi,v,e]

end Foundations.HybridROMImageTable
