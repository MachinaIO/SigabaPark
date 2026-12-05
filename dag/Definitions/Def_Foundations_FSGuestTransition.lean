import Definitions.Def_Foundations_FSReplayPass
import Definitions.Def_Foundations_FSGuestVerifyTape

/-! # Single-pass state transition for the deterministic ROM signature guest
The two external instructions update the signing cursor, chronological fresh
query log, programmed table, and challenge suffix. An oversized hash consumes
neither cursor. A repeated hash consumes a signing slot but no challenge.
The instruction law lifts to the original fixed-coin native forger for every
initial cache and input, including exhausted challenge and signing banks. -/
namespace Foundations.FSGuestTransition
open Cslib SigabaNeo ROM SigmaProtocol FSSignatureReplay FSClockedReplay FSReplayPass OracleComp Probability
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
variable (p : SigmaProtocol.Params) (ps : Signature.Params) (cap : ℕ) (d : Challenge p)
local instance : BEq Word := instBEqOfDecidableEq
noncomputable def step (q : Fin 2 × Word) (s : ServiceState p) : Word × ServiceState p :=
  let st := s.1
  if q.1=0 then
    let σ := signer ps p
    let v := σ.step (st.samples.headD σ.fallback) q.2
    (v.1,{st.record v.2 with samples:=st.samples.tail},s.2)
  else if q.2.length≤cap then
    match st.table.lookup q.2 with
    | some hit => (List.ofFn hit.1,{st with samples:=st.samples.tail},s.2)
    | none =>
      let c := s.2.1.headD d
      (List.ofFn c,⟨(q.2,c,some st.count)::st.table,st.log,st.count+1,st.samples.tail⟩,
        s.2.1.tail,s.2.2++[q.2])
  else ([],s)
theorem instruction (q : Fin 2 × Word) (s : ServiceState p) :
    oracle p ps cap d q s=PMF.pure (step p ps cap d q s) := by
  rcases s with ⟨st,cs,ls⟩
  by_cases sign : q.1=0
  · simp [oracle,ask,step,sign,interpret_query,handler,StateT.run,feed,runWithAnswers]
  · by_cases ok : q.2.length≤cap
    · simp only [oracle,ask,if_neg sign,if_pos ok,interpret_map,interpret_query,StateT.run_map,feed,step]
      have one : runWithAnswers d (query (spec:=fun _ : Word => Challenge p) q.2) cs=(cs.headD d,[q.2]) := rfl
      cases e : st.table.lookup q.2 <;>
        simp [handler,StateT.run,e,runWithAnswers_map,one,List.drop_one]
    · simp [oracle,ask,step,sign,ok,interpret_pure,feed]
theorem law (A : Machine 2) (x bits : Word) (s : ServiceState p) :
    (IDReplayNative.machine A (bound A x)).runWith (fun q s => PMF.pure (step p ps cap d q s))
      (IDPairLoader.outer (bits.take A.time) x) s=
    (IDReplayNative.machine A (bound A x)).runWith (oracle p ps cap d)
      (IDPairLoader.outer (bits.take A.time) x) s := by
  rw [show (fun q s => PMF.pure (step p ps cap d q s))=oracle p ps cap d from funext fun q => funext fun state => (instruction _ _ _ _ _ _).symm]
end Foundations.FSGuestTransition
