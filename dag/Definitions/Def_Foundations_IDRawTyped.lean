import Definitions.Def_Foundations_IDRuntimeWrapper
/-! # Relating the total startup interpreter to typed verifier states
Only reachable states and queries inside the original adversary clock require
protocol laws. The interpretation also retains the external host state. -/
namespace Foundations.IDRawTyped
open SigabaNeo Cslib Turing IDWholeRelay
def code {n m : ℕ} (p : Ports n m) : IDRawWrapper.Code n m := ⟨p.pre,p.post,p.port,p.limit⟩
noncomputable def view {n m : ℕ} {τ : Type} (p : Ports n m) (A : Machine n) (s : W)
    (O : Fin m × W → StateT τ PMF W) (x : W) (t : τ) :=
  (A.runWith (IDRawWrapper.joint (code p) O) x (s,t)).map (fun a => (a.1,a.2.2))
private theorem clip {n : ℕ} {τ : Type} (A : Machine n) (O : Fin n × W → StateT τ PMF W) (x : W) :
    A.runWith O x=A.runWith (fun q => O (q.1,q.2.take A.time)) x := by
  funext st
  unfold Machine.runWith ProbOracleComp.runWith OracleComp.runWith
  apply congrFun
  let coins := fun n => StateT.lift (σ:=τ) (ProbComp.unifOracle n)
  change OracleComp.interpret (OracleComp.sumHandler coins O) _=OracleComp.interpret (OracleComp.sumHandler coins _) _
  apply OracleComp.QueriesSatisfy.interpret_congr (MultiTapePTM.query_bounds_runOracle A.machine A.time x).2
  intro q hq
  cases q with
  | inl _ => rfl
  | inr q => dsimp [OracleComp.sumHandler];rw [List.take_of_length_le hq]
theorem run {n m : ℕ} {σ τ : Type} (p : Ports n m) (A : Machine n) (L : ℕ)
    (O : Fin m × W → StateT τ PMF W) (enc : σ → W) (inv : σ → Prop)
    (ask : Fin n → W → σ → Option W) (joint : Fin n × W → StateT (σ × τ) PMF W)
    (_width : ∀ s,inv s → (enc s).length≤p.stateCap)
    (pre : ∀ o q s,q.length≤A.time → inv s → (p.pre o).run (encodeTuple [q,enc s])=
      PMF.pure (IDRequestRoute.optionWord (ask o q s)))
    (post : ∀ o q s t,q.length≤A.time → inv s →
      IDSessionHandler.serve (p.post o) (p.port o) p.limit q (enc s) (ask o q s) O t=
        (joint (o,q) (s,t)).map fun a => ((a.1,enc a.2.1),a.2.2))
    (bounded : ∀ o q s t,q.length≤A.time → inv s → ∀ a∈(joint (o,q) (s,t)).support, inv a.2.1 ∧ a.1.length≤L)
    (s : σ) (valid : inv s) (x : W) (t : τ) :
    view p A (enc s) O x t=(A.runWith joint x (s,t)).map (fun a => (a.1,a.2.2)) := by
  let J := fun q : Fin n × W => joint (q.1,q.2.take A.time)
  let R := fun q : Fin n × W => IDRawWrapper.joint (code p) O (q.1,q.2.take A.time)
  let f := fun a : σ × τ => (enc a.1,a.2)
  have step (q : Fin n × W) (v : σ × τ) (hv : inv v.1) :
      R q (f v)=(J q v).map (fun a => (a.1,f a.2)) := by
    change ((p.pre q.1).run (encodeTuple [q.2.take A.time,enc v.1])).bind _=_
    rw [pre _ _ _ (List.length_take_le ..) hv,PMF.pure_bind,IDRawDecision.roundtrip]
    dsimp only [code,f,J]
    rw [post q.1 (q.2.take A.time) v.1 v.2 (List.length_take_le ..) hv,PMF.map_comp]
    rfl
  have map := SchnorrID.runWith_stateMap_inv J R f (fun v => inv v.1) step
    (fun q v hv z hz => (bounded q.1 _ v.1 v.2 (List.length_take_le ..) hv z hz).1)
    (A.machine.runOracle A.time x) (s,t) valid
  change A.runWith R x (f (s,t))=(A.runWith J x (s,t)).map _ at map
  unfold view
  rw [clip A (IDRawWrapper.joint (code p) O) x,clip A joint x]
  change (A.runWith R x (f (s,t))).map _=_
  rw [map,PMF.map_comp];rfl
end Foundations.IDRawTyped
