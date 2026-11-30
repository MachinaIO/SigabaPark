import Definitions.Def_Foundations_CramerShoup_Reductions

/-! # Message domains in the Cramer–Shoup cipher reduction

The external AE oracle and the simulated encryption oracle validate the query
against different parameter records. An empty cipher message domain makes
both external experiments identical for every machine and every key.
-/
namespace Foundations.CSM
open SigabaNeo Cslib

theorem noCipherPair (p : Cipher.Params) (he : p.msgLens = ∅) (b : Bool) (q : List Bool) :
    CPACipher.lorPair p b q = none := by
  unfold CPACipher.lorPair
  split <;> simp [Cipher.IsMsg,HasLen,he]

theorem sameCipherOracle (C : CramerShoup.Comp) (he : C.pC.msgLens = ∅) (z : List Bool) :
    AE.ccaOracle C.pC C.e true false z = AE.ccaOracle C.pC C.e true true z := by
  funext q cs
  simp only [AE.ccaOracle,noCipherPair _ he]

theorem cipherLaw_forces_equal (C : CramerShoup.Comp) (he : C.pC.msgLens = ∅)
    (A B : Machine 2) (D : PMF ℕ) (hb : CramerShoup.CipherLaw C A D B)
    (z : List Bool) (hz : z.length = C.pC.keyLen) :
    let game := fun b => CramerShoup.pr (D.bind fun α => D.bind fun β => D.bind fun γ =>
      (CramerShoup.restLaw C D).bind fun r => CramerShoup.run C b A α r β γ z
        (CramerShoup.dqL C α r β γ) (CramerShoup.badNone α r β γ)) CramerShoup.win
    game false = game true := by
  dsimp only
  rw [← hb false z hz,← hb true z hz,sameCipherOracle C he z]

theorem hybrid_accepts_pair (C : CramerShoup.Comp) (m₀ m₁ : List Bool)
    (h0 : PKE.IsMsg C.p m₀) (h1 : PKE.IsMsg C.p m₁) (h : m₀.length = m₁.length)
    (b : Bool) (v w tag k : List Bool) :
    CramerShoup.encAns C b v w tag k (encodeTuple [m₀,m₁]) =
      some ((AE.enc C.pC C.e k (if b then m₁ else m₀)).map (fun c => encodeTuple [v,w,tag,c])) := by
  simp only [CramerShoup.encAns,show 2 = [m₀,m₁].length by rfl,CPACipher.decodeArgs_encodeTuple,
    h0,h1,h,and_self,ite_true]

end Foundations.CSM
