import Definitions.Def_Foundations_ElGamalStatementSigma
import Definitions.Def_Foundations_SigmaVectorContinuation

/-! # Scalar arithmetic of the disjunctive Chaum–Pedersen encrypted-bit proof

The hidden branch uses a true nonce. The other branch uses a simulated
response and one challenge share. The commitment depends on no verifier
challenge; the response reads the stored share and nonces after it arrives. -/
namespace Foundations.ElGamalBitCoins
open Cslib SigmaCompose ElGamalStatementSigma Probability.PMF Crypto.Protocols.SigmaProtocol
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
abbrev Z (q : ℕ) := ZMod q
abbrev Coins (q : ℕ) := Fin 3 → Z q
abbrev Witness (q : ℕ) := Sum (Z q) (Z q)
abbrev View (G : Type) (q : ℕ) := ((G × G) × (G × G)) × (Z q × Z q × Z q)
def lin (g : G) (y : ElGamalStatementSigma.Cipher G) (x : Z q) := (x • g,x • y.1)
def simulated (g : G) (y : ElGamalStatementSigma.Cipher G) (c z : Z q) := lin g y z - c • y.2
def commit (g : G) (x : Witness q) (y : ElGamalStatementSigma.Cipher G) (w : Coins q) :=
  match x with
  | .inl _ => (lin g y (w 1), simulated g (choices g y).2 (w 0) (w 2))
  | .inr _ => (simulated g y (w 0) (w 1),lin g (choices g y).2 (w 2))
def response (x : Witness q) (w : Coins q) (c : Z q) :=
  match x with
  | .inl a => (c-w 0,w 1+(c-w 0)*a,w 2)
  | .inr b => (w 0,w 1,w 2+(c-w 0)*b)
def simulate (g : G) (y : ElGamalStatementSigma.Cipher G) (c : Z q) (w : Coins q) : View G q :=
  ((simulated g y (w 0) (w 1),simulated g (choices g y).2 (c-w 0) (w 2)),w 0,w 1,w 2)

private theorem three {A : Type} (f : Coins q → A) :
    (uniformOfFintype (Coins q)).map f =
    (uniformOfFintype (Z q)).bind fun a => (uniformOfFintype (Z q)).bind fun b =>
      (uniformOfFintype (Z q)).map fun c => f ![a,b,c] := by
  rw [←iid_uniformOfFintype]
  simp only [iid,monad_bind_eq_bind,PMF.pure_map,PMF.bind_pure_comp,PMF.map_comp,PMF.map_bind,
    PMF.bind_map,Function.comp_def]
  rfl

theorem honest (g : G) (x : Witness q) (y : ElGamalStatementSigma.Cipher G) (c : Z q) :
    (uniformOfFintype (Coins q)).map (fun w => (commit g x y w,response x w c)) =
      (bitP g (Function.Embedding.refl (Z q))).view x (choices g y) c := by
  rw [three]
  cases x <;>
    simp [SigmaCompose.Protocol.view,bitP,orP,pair,cp,RepeatedID.liftProtocol,chaumPedersen,linear,
      linearSimulate,commit,response,simulated,lin,choices,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]

theorem simulator (g : G) (y : ElGamalStatementSigma.Cipher G) (c : Z q) :
    (uniformOfFintype (Coins q)).map (simulate g y c) =
      (bitP g (Function.Embedding.refl (Z q))).sim (choices g y) c := by
  rw [three]
  simp [bitP,orP,pair,cp,RepeatedID.liftProtocol,chaumPedersen,linearSimulate,simulate,
    simulated,lin,choices,triple,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
end Foundations.ElGamalBitCoins
