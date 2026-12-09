import Definitions.Def_Foundations_StandardMACModes

/-! # CMAC final-block classification of an arbitrary binary word
A full terminal block belongs to the first class. The empty word and a short
terminal fragment belong to the second. Serializing the resulting parts recovers
the input, so the security theorem requires no external message embedding. -/
namespace Foundations.CMACRawParts
open SigabaNeo Cslib StandardMACPadding EncodedPRF CBCFreshSchedule PrefixCBCExpansion
open DualMaskPrefixGame (words encode)
open MaskedLastPrefix (related)
open RandomPrefixHybrid (source)

def readParts (n : ℕ) (hn : 0 < n) (w : List Bool) : Parts n :=
  if more : n < w.length then
    let t := readParts n hn (w.drop n)
    (PRF.wordFun n (w.take n) :: t.1,t.2)
  else if full : w.length = n then ([],.inl (PRF.wordFun n w))
  else ([],.inr ⟨w,by omega⟩)
termination_by w.length
decreasing_by simp; omega

def serialize {n : ℕ} (p : Parts n) : List Bool :=
  (p.1.map PRF.funWord).flatten ++ match p.2 with
    | .inl b => PRF.funWord b
    | .inr t => t.val

theorem recover (n : ℕ) (hn : 0<n) (w : List Bool) :
    serialize (readParts n hn w) = w := by
  have undo (x : List Bool) (hx : x.length=n) : PRF.funWord (PRF.wordFun n x) = x := by
    rw [←hx,PRF.funWord_wordFun]
  rw [readParts]
  split
  · rename_i more
    have ih := recover n hn (w.drop n)
    simp only [serialize,List.map_cons,List.flatten_cons,List.append_assoc] at *
    rw [undo _ (by simp [Nat.min_eq_left more.le]),ih,List.take_append_drop]
  · split
    · rename_i full
      simpa [serialize] using undo w full
    · rfl
termination_by w.length
decreasing_by simp; omega

def embedding (n T : ℕ) (hn : 0<n) : Relay.WordLe T ↪ Parts n :=
  ⟨fun w => readParts n hn w.val,fun {x y} h => Subtype.ext (by
    have r := congrArg serialize h
    simpa only [recover] using r)⟩

theorem security {Y : Type} [Fintype Y] [Nonempty Y] (n T : ℕ) (hn : 0<n)
    (Q : ℕ) (a : Tree (Relay.WordLe T) Y) (limit : ∀ f,(transcript f a).2.length ≤ Q)
    (F : PMF (words ((embedding n T hn).trans ⟨classes hn,classes_inj hn⟩) → Y)) :
    let embed := (embedding n T hn).trans ⟨classes hn,classes_inj hn⟩
    let K := Probability.PMF.uniformOfFintype (Bool → Block n)
    let U := Probability.PMF.uniformOfFintype (words embed → Y)
    let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Y)
    let r := fun (u v : words embed) => related u.val v.val
    let w := fun b G => RandomPrefixHybrid.guarded r (encode embed) K G a b
    |prob (source (encode embed) K F) (fun z => (transcript z.2 a).1=true) -
      prob V (fun f => (transcript f a).1=true)| ≤
      max |w false F - w false U| |w true F - w true U| + (Q.choose 2 : ℝ)/2^n := by
  exact StandardMACModes.cmac_bound hn (embedding n T hn) Q a limit F

end Foundations.CMACRawParts
