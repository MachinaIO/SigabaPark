import Definitions.Def_Foundations_SigmaOrRawCheckWire
import Definitions.Def_Foundations_SigmaOrRawAnswerGate

namespace Foundations.SigmaOrRawAnswerTerms
open SigabaNeo SigabaNeo.Tape.Prog Cslib MerkleBounds ShamirRoot SigmaActiveFiveGame IDHostCircuit
open SigmaOrRawIndex (Args domain state bank request dropPhase)
open SigmaOrRawCheckWire (checked query)
abbrev W := List Bool
noncomputable def index := checked.atField 0
noncomputable def chal := checked.atField 1
noncomputable def tagged := lookup Args.T (z:=SigmaOrRawIndex.size) (linear (by intro i;unfold SigmaOrRawIndex.size;omega)) index bank
noncomputable def args := request.cat (tupleW [dropPhase tagged,chal])
noncomputable def context := tupleW [state,checked,tagged]
noncomputable def saved := tupleW [args,context]
noncomputable def writeArgs := tupleW [index,bank,literal domain []]
noncomputable def update (i : Args) := seq (writeArgs.gate i) (IDSlotWrite.stage (writeArgs.gate i).bound i.T)
def stateAt (s : Bank) (j : ℕ) := (s.map tag).getD j []
end Foundations.SigmaOrRawAnswerTerms
