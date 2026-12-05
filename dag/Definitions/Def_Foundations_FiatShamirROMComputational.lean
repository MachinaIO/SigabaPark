import Definitions.Def_Foundations_FiatShamirROMProgramming
import Definitions.Def_Foundations_CPACipher

/-! # Embedding the one-conversation computational HVZK challenge
For §20.4.2, the embedded challenger returns an encoded transcript whose challenge is uniform.
Both worlds of the stable computational-HVZK oracle give exactly the required programmed
proof and complete ROM state after a common deterministic postprocessing. -/
namespace Foundations.FiatShamirROMComputational
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming

noncomputable def post (label : Word) (s : ROM.State) (raw : Word × Bool) : Word × ROM.State :=
  let xs := decodeTuple 3 raw.1
  result s label (xs.getD 0 [],xs.getD 2 []) (xs.getD 1 [])

theorem post_encode (label : Word) (s : ROM.State) (t c z : Word) :
    post label s (encodeTuple [t,c,z],true) = result s label (t,z) c := by
  simp [post,show decodeTuple 3 (encodeTuple [t,c,z]) = [t,c,z] from decodeTuple_encodeTuple [t,c,z]]

private theorem decode_enc {X : Type} (f : X ↪ Word) (x : X) : decodeBy f (f x) = some x := by
  classical
  unfold decodeBy
  split
  · rename_i hx; congr 1; apply f.injective; exact Classical.choose_spec hx
  · rename_i hn; exact (hn ⟨x,rfl⟩).elim

theorem embedded (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (x : R.X) (y : R.Y) (hxy : R.rel x y) (s : ROM.State) (label : Word) (sim : Bool) :
    ((chvzkOracle R p I sim (0,encodeTuple [R.encX x,R.encY y]) false).map (post label s)) =
    if sim then simulated p I y s label else programmed p I x y s label := by
  classical
  have pair := CPACipher.decodeArgs_encodeTuple [R.encX x,R.encY y]
  simp only [List.length_cons,List.length_nil] at pair
  simp only [chvzkOracle,Bool.false_eq_true,ite_false,pair,decode_enc,hxy,ite_true,PMF.map_comp]
  cases sim
  · simp only [Bool.false_eq_true,ite_false,programmed_transcript,convLaw,PMF.map_bind,PMF.map_comp,
      Function.comp_def,post_encode]
  · simp only [ite_true,simulated,simConvLaw,PMF.map_bind,PMF.map_comp,Function.comp_def,post_encode]

end Foundations.FiatShamirROMComputational
