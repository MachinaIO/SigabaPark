import Definitions.Def_Foundations_BonehBoyenAdaptiveForgery

/-! # Adaptive SG signing through the PRF game
The simulator carries a private signing journal. An ordinary legal signing
query issues exactly one native PRF query. The special message and rejected
queries issue none. Both PRF experiments use this same interpreter.
-/
namespace Foundations.BonehBoyen.SGOracle
open SigabaNeo SigabaNeo.Lattices.Algo Cslib
open AdaptiveForgery

def x (g : Group) (m : Word) := g.curve.desc.encScalar (val m)
def answer (g : Group) (a b : Fin g.q) (m y : Word) :=
  let r := wordNat y % g.q
  SignMachine.signature g r (base g (PRFSigner.exponent g a b (val m) r))
def exceptional (g : Group) (b : Fin g.q) := SignMachine.signature g b none

noncomputable def law (g : Group) (a b : Fin g.q) (f : Word → PMF Word) (m : Word) :=
  if a.val=val m then PMF.pure (exceptional g b) else (f (x g m)).map (answer g a b m)

theorem real (g : Group) (a b : Fin g.q) (p : PRF.Params) (I : Impl PRF.sig) (key m : Word) :
    law g a b (PRF.eval p I key) m =
      (SG.sign g p I ⟨a,b,key⟩ (val m)).map fun s => SignMachine.signature g s.1 s.2 := by
  by_cases h : a.val=val m <;> simp [law,SG.sign,answer,x,exceptional,PRFSigner.exponent,h,
    Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.map_bind,PMF.map,Function.comp_def] <;> rfl

abbrev Reply := fun _ : Port => Word
def inner (g : Group) (p : Signature.Params) (Q : ℕ) (a b : Fin g.q) (q : Port)
    (j : Journal) : ProbOracleComp Reply (Word × Journal) :=
  if Signature.IsMsg p q.2 ∧ j.length<Q then
    let save := fun s => (s,j++[(q.2,s)])
    if a.val=val q.2 then pure (save (exceptional g b)) else
      (fun y => save (answer g a b q.2 y)) <$> ProbOracleComp.query (0,x g q.2)
  else pure ([],j)

noncomputable def client {α : Type} (g : Group) (p : Signature.Params) (Q : ℕ)
    (a b : Fin g.q) (P : ProbOracleComp Reply α) (j : Journal) :=
  (OracleComp.interpret (OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) (inner g p Q a b)) P).run j

theorem step (g : Group) (p : Signature.Params) (Q n : ℕ) (a b : Fin g.q)
    (hin : Sampler.width g.q=n) (f : Word → PMF Word) (q : Port) (j : Journal) :
    (ProbOracleComp.runWith (PRF.evalOracle n f) (inner g p Q a b q j) ()).map
      (fun r => (r.1.1,r.1.2,r.2)) =
    (oracle p Q (law g a b f) q j).map (fun r => (r.1,r.2,())) := by
  have len : (x g q.2).length=n := by
    simpa [x,DLog.GroupDesc.encScalar,DLog.ECParams.desc,DLog.bitsLE,Sampler.width,Pairing.Params.q] using hin
  by_cases ok : Signature.IsMsg p q.2 ∧ j.length<Q
  · by_cases h : a.val=val q.2 <;>
      simp [inner,oracle,law,ok,h,ProbOracleComp.runWith_pure,ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query,PRF.evalOracle,len,PMF.map_comp,Function.comp_def]
  · simp [inner,oracle,ok]

theorem adaptive_prf {α : Type} (g : Group) (p : Signature.Params) (Q n : ℕ)
    (a b : Fin g.q) (hin : Sampler.width g.q=n) (f : Word → PMF Word)
    (P : ProbOracleComp Reply α) (j : Journal) :
    (ProbOracleComp.runWith (PRF.evalOracle n f) (client g p Q a b P j) ()).map Prod.fst =
      ProbOracleComp.runWith (oracle p Q (law g a b f)) P j := by
  let joint := fun (q : Port) (s : Journal × Unit) =>
    (ProbOracleComp.runWith (PRF.evalOracle n f) (inner g p Q a b q s.1) s.2).map
      (fun r => (r.1.1,r.1.2,r.2))
  have st (q : Port) (s : Journal × Unit) :
      (joint q s).map (Prod.map id Prod.fst) = oracle p Q (law g a b f) q s.1 := by
    rcases s with ⟨s,⟨⟩⟩
    dsimp only [joint]
    rw [step g p Q n a b hin,PMF.map_comp]
    exact PMF.map_id _
  have h := ProbOracleComp.runWith_map_state joint (oracle p Q (law g a b f)) Prod.fst st P (j,())
  rw [client,ProbOracleComp.runWith_run_interpret,PMF.map_comp]
  exact h

end Foundations.BonehBoyen.SGOracle
