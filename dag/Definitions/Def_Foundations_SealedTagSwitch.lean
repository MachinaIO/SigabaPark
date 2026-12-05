import Definitions.Def_Foundations_SealedTagPRF
import Definitions.Def_Foundations_SealedTagFinalPad
import Definitions.Def_Foundations_CTR_Impl

/-! Theorem 9.3: key switching and the birthday charge in a single comparison
including the adaptively selected final IV. A scheduled but unused IV carries
a pad independent of the machine's view. -/
namespace Foundations.SealedTagSwitch
open Cslib SigabaNeo Probability.PMF RandomNonceCollision SealedTagHybrid SealedTagBirthday SealedTagPRF

noncomputable def reader {v k : ℕ} (r : Local v k) : Reader v k := fun z q s => ProbComp.eval (r z q s)
noncomputable def pick {v k : ℕ} (r : Local v k) (A : Machine 1) (w : W) (iv : View → BitString v)
    (xs : Nonces v A.time) (ys : Keys k A.time) :=
  (saved (reader r) A w (fun i => (xs i,ys i))).map (fun z => (iv z,z))

theorem presampled {v k : ℕ} (r : Local v k) (A : Machine 1) (w : W) (iv : View → BitString v)
    (test : View → BitString k → ProbComp Bool) :
    (uniformOfFintype (PRF.Funs v k)).bind (play r A w iv test) =
      SealedTagFinalPad.tableGame v k A.time (pick r A w iv) (fun z y => ProbComp.eval (test z y)) := by
  unfold SealedTagFinalPad.tableGame
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext f
  let law := (uniformOfFintype (BitString v)).map (fun x => (x,f x))
  have he := presample law (reader r) A w
  simp only [law,iid_map,PMF.bind_map,online,Function.comp_def] at he
  unfold play
  change ((A.runWith (fun q h => (uniformOfFintype (BitString v)).bind
    (fun x => reader r (x,f x) q h)) w []).bind _) = _
  rw [← he, PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext xs
  simp [pick,PMF.bind_map,Function.comp_def]

noncomputable def ideal {v k : ℕ} (r : Local v k) (A : Machine 1) (w : W) (iv : View → BitString v)
    (test : View → BitString k → ProbComp Bool) :=
  SealedTagFinalPad.independentGame v k A.time (pick r A w iv) (fun z y => ProbComp.eval (test z y))

def params (s keyBits v k : ℕ) : PRF.Params := ⟨s,keyBits,v,k⟩
noncomputable def primitive (s keyBits v k : ℕ) (I : Impl PRF.sig) (key : BitString keyBits) (x : BitString v) :=
  PRF.wordFun k (CTRI.outF (I.machine PRF.Alg.eval) (encodeTuple [PRF.paramsWord (params s keyBits v k),PRF.funWord key,PRF.funWord x]))
noncomputable def keyed (s keyBits v k : ℕ) (I : Impl PRF.sig) :=
  (uniformOfFintype (BitString keyBits)).map (primitive s keyBits v k I)

theorem primitive_law (s keyBits v k : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s keyBits v k) I)
    (key : BitString keyBits) (x : BitString v) :
    PRF.eval (params s keyBits v k) I (PRF.funWord key) (PRF.funWord x) =
      PMF.pure (PRF.funWord (primitive s keyBits v k I key x)) := by
  let p := params s keyBits v k
  let z := CTRI.outF (I.machine PRF.Alg.eval) (encodeTuple [PRF.paramsWord p,PRF.funWord key,PRF.funWord x])
  have he : PRF.eval p I (PRF.funWord key) (PRF.funWord x) = PMF.pure z := CTRI.eval_eq_outF ..
  have hl := hf _ _ (PRF.funWord_length key) (PRF.funWord_length x) z (by rw [he];simp)
  change z.length=k at hl
  have hw := PRF.funWord_wordFun z
  rw [hl] at hw
  exact he.trans (congrArg PMF.pure hw.symm)

noncomputable def observes {v k : ℕ} (D : PMF (PRF.Funs v k)) (a : Target v k Bool) :=
  ((D.bind fun f => run f a) true).toReal

theorem comparison (s keyBits v k : ℕ) (I : Impl PRF.sig) (p : MAC.Params) (M : Impl MAC.sig)
    (km : W) (t j : ℕ) (A : Machine 1) (w : W) (iv : View → BitString v)
    (test : View → BitString k → ProbComp Bool) :
    let r := localSign p M km v k t j
    let a := terminal r A w iv test
    let D := keyed s keyBits v k I
    a.IsQueryBounded (A.time+1) ∧
    |((D.bind (play r A w iv test)) true).toReal - (ideal r A w iv test true).toReal| ≤
      |observes D a - observes (uniformOfFintype (PRF.Funs v k)) a| + (A.time.choose 2 : ℝ)/2^v := by
  dsimp only
  let r := localSign p M km v k t j
  obtain ⟨hq,he⟩ := evaluation r A w iv test
  refine ⟨hq,?_⟩
  have h := SealedTagFinalPad.bound v k A.time (pick r A w iv) (fun z y => ProbComp.eval (test z y))
  rw [← presampled] at h
  change |(((keyed s keyBits v k I).bind (play r A w iv test)) true).toReal - (ideal r A w iv test true).toReal| ≤
    |observes _ (terminal r A w iv test) - observes _ (terminal r A w iv test)| + _
  unfold observes
  simp only [he]
  exact (abs_sub_le _ _ _).trans (add_le_add_right h _)

end Foundations.SealedTagSwitch
