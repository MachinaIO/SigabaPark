import Definitions.Def_Foundations_IDReplayNative
import Definitions.Def_Foundations_FSIdentificationReplay

/-! # Serialized fixed-coin signature replay with adaptive challenge and signing banks
The source is a native two-port tape machine. A pass loads its saved coins and
public input from two frames. The stateful answering service tracks signing
samples, programmed coordinates, remaining challenges and the chronological
list of fresh addresses, including the final verifier lookup. -/
namespace Foundations.FSReplayPass
open SigabaNeo Cslib ROM SigmaProtocol FSSignatureReplay FSClockedReplay OracleComp
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction

abbrev Cache (p : SigmaProtocol.Params) := Crypto.Protocols.SigmaProtocol.ForkingReduction.State Word (Challenge p) Word (Sample p)
abbrev ServiceState (p : SigmaProtocol.Params) := Cache p × List (Challenge p) × List Word
variable (p : SigmaProtocol.Params)

def feed {X : Type} (d : Challenge p) (prog : OracleComp (fun _ : Word => Challenge p) X)
    (bank : List (Challenge p)) (log : List Word) : X × List (Challenge p) × List Word :=
  let v := runWithAnswers d prog bank
  (v.1,bank.drop v.2.length,log++v.2)

theorem feed_bind {X Y : Type} (d : Challenge p) (P : OracleComp (fun _ : Word => Challenge p) X)
    (K : X → OracleComp (fun _ : Word => Challenge p) Y) (cs : List (Challenge p)) (log : List Word) :
    feed p d (P >>= K) cs log=let v := feed p d P cs log; feed p d (K v.1) v.2.1 v.2.2 := by
  simp [feed,runWithAnswers_bind,List.drop_drop,List.append_assoc,Nat.add_comm]

variable (ps : Signature.Params) (cap : ℕ)
noncomputable def oracle (d : Challenge p) (q : Fin 2 × Word) (s : ServiceState p) :=
  let P := (interpret (handler (signer ps p)) (ask p cap q.1 q.2)).run s.1
  let v := feed p d P s.2.1 s.2.2
  PMF.pure (v.1.1,v.1.2,v.2)

def base (o : Fin 2) (w : Word) := OracleComp.query (spec := fun _ : Fin 2 × Word => Word) (o,w)

theorem trace {X : Type} (d : Challenge p) (P : OracleComp (fun _ : Fin 2 × Word => Word) X)
    (s : ServiceState p) :
    ProbOracleComp.runWith (oracle p ps cap d) (interpret (fun q => raw q.1 q.2) P) s =
      let H := fun q : Fin 2 × Word => interpret (handler (signer ps p)) (ask p cap q.1 q.2)
      let v := feed p d ((interpret H P).run s.1) s.2.1 s.2.2
      PMF.pure (v.1.1,v.1.2,v.2) := by
  induction P using OracleComp.induction generalizing s with
  | pure a => simp [interpret_pure,StateT.run_pure,feed,ProbOracleComp.runWith_pure]
  | query_bind q k ih =>
    simp only [interpret_bind,interpret_query,raw,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
      oracle,PMF.pure_bind,StateT.run_bind,feed_bind]
    exact ih _ _

noncomputable def bound (A : Machine 2) (x : Word) := 2*(A.time+x.length)+2

theorem fits (A : Machine 2) (x bits : Word) :
    (IDPairLoader.outer (bits.take A.time) x).length≤bound A x := by
  simp [IDPairLoader.outer,Turing.MultiTapeTM.length_frame,bound];omega

variable {R : Relation} (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y)

noncomputable def pass (d : Challenge p) (A : Machine 2) (x bits : Word) (ss : List (Sample p)) (cs : List (Challenge p)) :=
  ((IDReplayNative.machine A (bound A x)).runWith (oracle p ps cap d)
    (IDPairLoader.outer (bits.take A.time) x) (⟨[],[],0,ss⟩,cs,[])).map fun r =>
      let v := feed p d (finish (check ps p I y) (candidate r.1,r.2.1)) r.2.2.1 r.2.2.2
      (v.1,v.2.2)

theorem correct (d : Challenge p) (A : Machine 2) (x bits : Word) (ss : List (Sample p)) (cs : List (Challenge p)) :
    pass p ps cap I y d A x bits ss cs=PMF.pure (runWithAnswers d
      (program (signer ps p) (check ps p I y) (client p cap A x bits) ss) cs) := by
  rw [pass,IDReplayNative.run _ _ _ _ _ _ (fits ..)]
  have e := trace p ps cap d (A.machine.runCoins base (bits.take A.time) x) (⟨[],[],0,ss⟩,cs,[])
  simp only [Turing.MultiTapePTM.interpret_runCoins,base,interpret_query,raw] at e
  rw [← interpret_interpret (fun q : Fin 2 × Word => ask p cap q.1 q.2) (handler (signer ps p)),Turing.MultiTapePTM.interpret_runCoins] at e
  simp only [base,interpret_query] at e
  rw [e,PMF.pure_map]
  unfold Crypto.Protocols.SigmaProtocol.ForkingReduction.program client
  rw [interpret_map,StateT.run_map]
  simp only [map_bind,runWithAnswers_bind,feed,runWithAnswers_map,List.nil_append]

end Foundations.FSReplayPass
