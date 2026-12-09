import Definitions.Def_Foundations_ROMStatefulDriver
import Definitions.Def_Foundations_ThresholdGSProgrammableReconstruct

/-! # Clocked setup and adaptive dispatch for programmable GS reducers
The extra ports initialize the private register from the public-key input
and fetch its public view. Public hash, LR and decryption requests then
execute against that register and the ordinary challenger. -/
namespace Foundations.ThresholdGSProgrammableDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM ROMStatefulDriver
variable {e : ℕ}

noncomputable def client (A : Machine 3) (N V : ℕ) : Machine 5 :=
  InSubmit.submit (QFetchU.machine [] V A) N

def operations (query : Plan 3 e) (view init : Machine) : Plan 5 e :=
  Fin.append query ![localM view,localM init]

noncomputable def limit (view init : Machine) (query : Plan 3 e) : ℕ :=
  (headM (operations query view init) 3).cost

noncomputable def reducer (A : Machine 3) (N L : ℕ) (query : Plan 3 e) (view init : Machine) : Machine e :=
  machine (operations query view init) (client A N (limit view init query)) L []

theorem execution {σ : Type} (A : Machine 3) (N L : ℕ) (query : Plan 3 e) (view init : Machine)
    (O : Fin e × Word → StateT σ PMF Word) (x : Word) (hx : x.length=N) (s : σ) :
    let F := operations query view init
    let J := host F L O
    (reducer A N L query view init).runWith O x s =
      ((J (4,x) ([],s)).bind fun a => (J (3,[]) a.2).bind fun r =>
        A.runWith (fun q => J (q.1.castSucc.castSucc,q.2)) r.1 r.2).map (fun r => (r.1,r.2.2)) := by
  intro F J
  rw [reducer,ROMStatefulDriver.run,client,InSubmit.runWith_submit _ _ _ x hx]
  apply congrArg (PMF.map _)
  apply congrArg (PMF.bind _)
  funext a
  apply QFetchU.machine_law
  intro r hr
  change r ∈ ((OPRFOneMorePairResult.effect view (encodeTuple [a.2.1,[]])).map (fun z => (z.1,z.2,a.2.2))).support at hr
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  exact (sizes view _ v hv).1

theorem totalCost (A : Machine 3) (N L : ℕ) (query : Plan 3 e) (view init : Machine) :
    let F := operations query view init
    let D := client A N (limit view init query)
    (reducer A N L query view init).cost ≤
      (InlineFwd.fwdFactor0 (ports F D.time L []) (clock F D.time L []) (width F D.time L []) 0 *
       InlineFwd.wsFactor 0) * D.cost := by
  exact ROMStatefulDriver.cost .. 
end Foundations.ThresholdGSProgrammableDriver
