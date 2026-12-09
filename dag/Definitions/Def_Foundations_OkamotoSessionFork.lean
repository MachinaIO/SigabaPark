import Definitions.Def_Foundations_OkamotoSingleSampled
import Definitions.Def_Foundations_OkamotoPublicCheck
import Definitions.Def_Foundations_Impl_Okamoto_Machines

/-! Instantiate the native single-source fork at the actual Okamoto algorithms.
The public header contains only group elements. The verifier predicate is the
same one decided by the runtime-base checker. -/
namespace Foundations.OkamotoSessionFork
open SigabaNeo Cslib DLog SigmaNativeFinalResume OkamotoSingleActive OkamotoAdaptiveFork
open scoped ENNReal
abbrev F (P : ZpParams) := ZMod P.q
abbrev Challenge (p : SigmaProtocol.Params) := Fin p.chalLen → Bool
noncomputable def algorithms (P : ZpParams) (p : SigmaProtocol.Params) (t : ℕ) (h : F P) :=
  Okamoto.implementation P p t (P.elt h.val)
def input (P : ZpParams) (y : F P × F P) := encodeTuple [P.elt y.1.val,P.elt y.2.val]
noncomputable def codec (P : ZpParams) (v : P.Valid) (p : SigmaProtocol.Params) :
    Codec (Challenge p) (F P) (F P × F P) :=
  ⟨List.ofFn,decodeBy (Okamoto.model P v 0).vword,decodeBy (Okamoto.model P v 0).xword,0,0,fun _ => false⟩
open Classical in
noncomputable def check (P : ZpParams) (v : P.Valid) (p : SigmaProtocol.Params) (y : F P × F P)
    (T : List Bool) (c : Challenge p) (z : List Bool) := decide (Okamoto.Verify.Acc P v y.1 y.2 T (List.ofFn c) z)
theorem checked (P : ZpParams) (v : P.Valid) (p : SigmaProtocol.Params) (y : F P × F P)
    (T : List Bool) (c : Challenge p) (z : List Bool) :
    (Okamoto.PublicCheck.machineV P p).run (encodeTuple [P.elt y.1.val,(Okamoto.model P v y.1).yword y.2,T,List.ofFn c,z])=
      PMF.pure (encodeTuple [[check P v p y T c z]]) :=
  Okamoto.PublicCheck.run_verify P p v _ _ _ _ _ (by simp [SigmaProtocol.IsChal])
end Foundations.OkamotoSessionFork
