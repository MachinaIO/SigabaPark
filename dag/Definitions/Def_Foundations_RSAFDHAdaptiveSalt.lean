import Definitions.Def_Foundations_RSAFDHAdaptiveForgery

/-! # Canonical salted coordinates of the full random function
For either signing bit the image table is obtained directly from the
shared eager ROM cell. Queries outside the framed signing domain retain
their genuine public answers. -/
namespace Foundations.RSAFDHAdaptiveSalt
open Classical SigabaNeo Cslib ROM FDHWholeOracle FDHGeneratedKeyGame RSAFDHMachineGame
variable {n : ℕ} [NeZero n]

def word {m : ℕ} (j : Msg m) (b : Bool) := encodeTuple [[b],List.ofFn j]

noncomputable def address (h : ROM.Params) (m : ℕ) (room : 2*m+4≤h.maxInput) (j : Msg m) (b : Bool) : Address h.maxInput :=
  let q := word j b
  ⟨⟨q.length,by dsimp [q,word];simp [GGM.length_encodeTuple'];omega⟩,PRF.wordFun q.length q⟩

noncomputable def roots (h : ROM.Params) (m e : ℕ) (room : 2*m+4≤h.maxInput) (hb : 2^h.outLen<n)
    (perm : Function.Bijective (fun x : ZMod n => x^e)) (f : Values h) (u : Msg m × Bool) : ZMod n :=
  (Equiv.ofBijective _ perm).symm (((RSAFDHRangeROM.rank h.outLen hb).symm
    (BitString.equivFin h.outLen (f (address h m room u.1 u.2)))).val)

theorem power (h : ROM.Params) (m e : ℕ) (room : 2*m+4≤h.maxInput) (hb : 2^h.outLen<n)
    (perm : Function.Bijective (fun x : ZMod n => x^e)) (f : Values h) (u : Msg m × Bool) :
    roots h m e room hb perm f u ^ e = ((RSAFDHRangeROM.rank h.outLen hb).symm
      (BitString.equivFin h.outLen (f (address h m room u.1 u.2)))).val :=
  (Equiv.ofBijective _ perm).apply_symm_apply _

theorem positive (h : ROM.Params) (m e : ℕ) (room : 2*m+4≤h.maxInput) (hb : 2^h.outLen<n)
    (perm : Function.Bijective (fun x : ZMod n => x^e)) (f : Values h) (u : Msg m × Bool) :
    roots h m e room hb perm f u ^ e≠0 := by
  rw [power]
  intro eq
  have mem := ((RSAFDHRangeROM.rank h.outLen hb).symm (BitString.equivFin h.outLen (f (address h m room u.1 u.2)))).property
  rw [eq] at mem
  simpa using ((RSARevealRange.membership _ hb _).mp mem).1

theorem imageWord (h : ROM.Params) (m e : ℕ) (room : 2*m+4≤h.maxInput) (hb : 2^h.outLen<n)
    (perm : Function.Bijective (fun x : ZMod n => x^e)) (f : Values h) (u : Msg m × Bool) :
    RSAFDHWordDriver.word h.outLen hb (roots h m e room hb perm f u ^ e)=f (address h m room u.1 u.2) := by
  rw [power]
  let y := (RSAFDHRangeROM.rank h.outLen hb).symm (BitString.equivFin h.outLen (f (address h m room u.1 u.2)))
  change RSAFDHWordDriver.word _ _ y.val=_
  rw [RSAFDHWordDriver.word,dif_pos y.property]
  simp [y]

theorem sound {q : Word} {xs : List Word} (eq : decodeArgs 2 q=some xs) : encodeTuple xs=q := by
  unfold decodeArgs at eq
  split at eq
  next h => cases eq;exact (Classical.choose_spec h).2
  next => contradiction

theorem publicRead (h : ROM.Params) (m L e : ℕ) (room : 2*m+4≤h.maxInput) (hb : 2^h.outLen<n)
    (perm : Function.Bijective (fun x : ZMod n => x^e)) (f : Values h) (q : Word) :
    let other := fun w => FDHWholeOracle.read h f (true,w)
    (pair m h.outLen L hb other).hash (fun j b => roots h m e room hb perm f (j,b)^e) q=other q := by
  intro other
  unfold pair
  dsimp only
  cases parsed : decodeArgs 2 q with
  | none => rfl
  | some l =>
    rcases l with _|⟨w,l⟩ <;> try rfl
    rcases w with _|⟨b,tail⟩ <;> try rfl
    rcases tail with _|⟨u,tail⟩ <;> try rfl
    rcases l with _|⟨x,l⟩ <;> try rfl
    rcases l with _|⟨u,l⟩ <;> try rfl
    cases hx : RSAFDHMachineGame.read m x with
    | none => simp [hx]
    | some j =>
      have can := RSAFDHAdaptiveForgery.canonical _ _ _ hx
      have wire : word j b=q := by simpa [word,can] using sound parsed
      have fit : (word j b).length≤h.maxInput := by simp [word,GGM.length_encodeTuple'];omega
      simp only [hx,Option.bind_some,Option.pure_def,Option.getD_some,imageWord]
      rw [←wire]
      simp [other,FDHWholeOracle.read,fit,address,hx]
end Foundations.RSAFDHAdaptiveSalt
