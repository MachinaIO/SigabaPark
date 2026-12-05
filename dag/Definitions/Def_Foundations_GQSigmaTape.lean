import Definitions.Def_Foundations_GQIDImpl
import Definitions.Def_Foundations_SigmaStat
/-! # Native Sigma algorithms for RSA-root identification (Theorem 19.13)
Witnesses and statements are canonical fixed-width RSA units. The verifier
checks the complete input frame before interpreting any adversarial field.
The verifier and extractor run their deterministic, coin-fixed transitions. -/
namespace Foundations.GQSigmaTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashStages RSAHashWires GQTape GQIDVerifier GQIDAlgorithms
abbrev Wd := List Bool
abbrev relation (w n e : ℕ) [NeZero n] (hw : n<2^w) : SigmaProtocol.Relation where
  X := U n
  Y := U n
  encX := ⟨word w,word_inj w n hw⟩
  encY := ⟨word w,word_inj w n hw⟩
  rel x y := x^e=y
  desc := encodeTuple [toBits w n,toBits w e]
def respArg := tuple [.reg 0,.reg 1,.reg 3,.reg 4]
noncomputable def response (P w h n : ℕ) := seq (route [P,w,w,w,h] respArg) (respond P w h n)
def verArg (w h : ℕ) := tuple [.reg 1,.reg 2,.cat (.reg 3) (.literal (List.replicate (w-h) false)),.reg 4]
def bad (P w h : ℕ) := [List.replicate P false,toBits w 0,toBits w 0,toBits h 0,toBits w 0]
noncomputable def verifier (P w h n e : ℕ) :=
  let ks := [P,w,w,h,w]
  (SigmaPacket.machine (layout ks) (encodeTuple (bad P w h))).andThenLin
    ((route ks (verArg w h)).M.andThenLin (GQChecked.validator w n e))
def extArg (w n : ℕ) := tuple [.literal (toBits w n),.reg 1,.reg 3,.reg 4,.reg 5,.reg 6]
noncomputable def extractor (P w h n e : ℕ) := seq (route [P,w,w,h,w,h,w] (extArg w n))
  (seq (GQExtract.extractor w h e) (routeN w [] (tuple [.input])))
def simArg (w n e : ℕ) := tuple [.literal (toBits w n),.literal (toBits w e),.reg 1,.reg 2]
noncomputable def simulator (P k h n e s : ℕ) := let w := k+1
  seq (route [P,w,h] (simArg w n e)) (simulate k w h s)
noncomputable def implementation (P k h n e s : ℕ) : Impl SigmaProtocol.sig where
  machine i := let w := k+1
    ![(generate P k n e s [w,w]).M,(response P w h n).M,fixed (verifier P w h n e),
      fixed (extractor P w h n e).M,(simulator P k h n e s).M] i
  deterministic i hi := by
    fin_cases i
    · contradiction
    · contradiction
    · exact fixed_det _
    · exact fixed_det _
    · contradiction

theorem response_law (pw : Wd) (w h n : ℕ) [NeZero n] (hw : n<2^w) (x y r : U n) (c : Wd) (hc : c.length=h) :
    (response pw.length w h n).M.run (encodeTuple [pw,word w x,word w y,word w r,c])=
      PMF.pure (encodeTuple [word w (r*x^(val c))]) := by
  have prep := route_run [pw.length,w,w,w,h] respArg [pw,word w x,word w y,word w r,c] (by simp [word,hc])
  rw [response,followed _ _ _ _ prep]
  simpa [respArg,eval] using response_run pw w h n hw x r c hc

theorem simulator_law (pw : Wd) (k h n e s : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^(k+1))
    (he : e<2^(k+1)) (y : U n) (c : Wd) (hc : c.length=h) :
    (simulator pw.length k h n e s).M.run (encodeTuple [pw,word (k+1) y,c])=
      (GQSample.coins (k+1) s n).map fun z => encodeTuple [word (k+1) (z^e/y^(val c)),word (k+1) z] := by
  let w := k+1
  have prep := route_run [pw.length,w,h] (simArg w n e) [pw,word w y,c] (by simp [word,hc])
  have v := simulate_run k w h s n e (val c) hn hw he (hc ▸ val_lt c) y
  dsimp only at v
  rw [show toBits h (val c)=c from hc ▸ toBits_val c] at v
  rw [simulator,followed _ _ _ _ prep]
  simpa [simArg,eval] using v

theorem extract_law (pw : Wd) (w h n e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (hh : 0<h)
    (hp : e.Prime) (y t z z' : U n) (c d : Fin e) (hc : c.val<2^h) (hd : d.val<2^h) (ne : c≠d)
    (acc : z^e=t*y^c.val) (acc' : z'^e=t*y^d.val) :
    ∃ u : U n,u^e=y ∧ (extractor pw.length w h n e).M.run
      (encodeTuple [pw,word w y,word w t,toBits h c.val,word w z,toBits h d.val,word w z'])=
        PMF.pure (encodeTuple [word w u]) := by
  obtain ⟨u,eq,law⟩ := GQExtract.extract_run w h e y t z z' c d hn hw hh hp hc hd ne acc acc'
  refine ⟨u,eq,?_⟩
  let ws := [pw,word w y,word w t,toBits h c.val,word w z,toBits h d.val,word w z']
  have prep := route_run [pw.length,w,w,h,w,h,w] (extArg w n) ws (by simp [ws,word])
  rw [extractor,followed _ _ _ _ prep]
  have raw : (GQExtract.extractor w h e).M.run (eval id (encodeTuple ws) ws (extArg w n))=PMF.pure (word w u) := by
    simpa [ws,extArg,eval] using law
  rw [followed _ _ _ _ raw]
  simpa [routeN,eval] using routing w [] (tuple [.input]) (word w u) (by simp [word])
end Foundations.GQSigmaTape
