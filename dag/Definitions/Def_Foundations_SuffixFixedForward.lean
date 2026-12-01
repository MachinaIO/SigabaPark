import Definitions.Def_Foundations_Cascade_ClosedReduction

/-! A fixed live cascade cell starts the existing native packet forwarder at
a specified level and position. The adversary and its random tape are unchanged. -/
namespace Foundations.SuffixFixedForward
open SigabaNeo Cascade
noncomputable def fixed (x : ForwardCost.Args) (initial : List Bool) :=
  (InlineFwd.fwdMachine (fun _ : Fin 1 => ForwardCost.handler x) x.A initial (ForwardCost.handler x).time x.R).fixInput x.pw
noncomputable def budget (x : ForwardCost.Args) (ws : List Bool) :=
  (x.pw.length+2)*(x.pw.length+3)*((InlineFwd.fwdFactor0 (fun _ : Fin 1 => ForwardCost.handler x)
    (ForwardCost.handler x).time x.R ws.length*InlineFwd.wsFactor ws.length)*x.A.cost)
theorem cost (x : ForwardCost.Args) (ws : List Bool) : (fixed x ws).cost≤budget x ws :=
  (HMAC.RedInput.nmacRed_cost _ _).trans (Nat.mul_le_mul_left _ (InlineFwd.cost_fwdMachine_le ..))
open SigabaNeo SigabaNeo.Inline Cslib Turing
open Cascade
open Cascade.PrivateState NMAC ForwardCost ForwardPhases Relay InlineFwd

section
variable (s k n ell s' t1 : ℕ) (f : Impl PRF.sig) (F : Word → Word → Word)
  (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
  (A : Machine 1) (M : Machine) (E : ℕ) (enc : Private → Word) (Inv : Private → Prop)

theorem forwarding (st₀ : Private)
    (prep : Word → Private → PMF (Word × Word))
    (resume : Word → Word → Word → PMF (Word × Private))
    (init : Inv st₀)
    (encoded : ∀ st,Inv st → (enc st).length≤E)
    (prepare : ∀ q st,q.length≤A.time → Inv st →
      M.run (encodeTuple [q,enc st]) = (prep q st).map (fun z => encodeTuple [ComparePhase.request z.1 k,z.2]))
    (stageBound : ∀ q st,q.length≤A.time → Inv st → ∀ z∈(prep q st).support,z.1.length≤n ∧ z.2.length≤E)
    (finish : ∀ q st,q.length≤A.time → Inv st → ∀ z∈(prep q st).support,∀ a : Word,a.length≤k →
      M.run (encodeTuple [q,encodeTuple [a,z.2]]) = (resume q a z.2).map (fun r => encodeTuple [r.1,enc r.2]))
    (step : ∀ V : Word → Word,(∀ x : Word,x.length=n → (V x).length=k) →
      ∀ o q st,q.length≤A.time → Inv st →
      (prep q st).bind (fun z => resume q (Foundations.Cascade.ForwardReduction.hostAnswer n V z.1) z.2) =
      BoundedDispatch.oracle s k n ell s' t1 (Nat.log 2 A.time+1) A.time f V (o,q) st)
    (preserve : ∀ q st,q.length≤A.time → Inv st → ∀ z∈(prep q st).support,∀ a : Word,a.length≤k →
      ∀ r∈(resume q a z.2).support, Inv r.2 ∧ r.1.length≤k) :
    ∀ V : Word → Word, (∀ x : Word,x.length=n → (V x).length=k) →
    ((fixed (ForwardReduction.args s k n ell s' A M E) (enc st₀)).runWith
      (PRF.evalOracle n fun a => PMF.pure (V a)) (PRF.paramsWord (prfP s k n)) ()).map Prod.fst =
    (A.runWith (BoundedDispatch.oracle s k n ell s' t1 (Nat.log 2 A.time+1) A.time f V)
      (PrefixFreePRF.paramsWord (cp (prfP s k n) ell s')) st₀).map Prod.fst := by
  intro V hV
  let X := ForwardReduction.args s k n ell s' A M E
  let O := PRF.evalOracle n (fun a => PMF.pure (V a))
  let sim := BoundedDispatch.oracle s k n ell s' t1 (Nat.log 2 A.time+1) A.time f V
  let joint := fun (q : Q) (t : Private × Unit) => (sim q t.1).map fun z => (z.1,(z.2,t.2))
  have hlen (x : Word) : (Foundations.Cascade.ForwardReduction.hostAnswer n V x).length≤k := by
    by_cases h : x.length=n <;> simp [Foundations.Cascade.ForwardReduction.hostAnswer,h,hV]
  have hr (o : Fin 1) (q : Word) (st : Private) (hq : q.length≤A.time) (hs : Inv st) :
      FwdRuns O (ForwardCost.handler X) (layout q [] (enc st))
        (fun u => (joint (o,q) (st,u)).map fun r => (layout q r.1 (enc r.2.1),r.2.2)) := by
    let post := fun z : Word × Word => (resume q (Foundations.Cascade.ForwardReduction.hostAnswer n V z.1) z.2).map fun r => (r.1,enc r.2)
    have hh := realizes M A.time E n k q (enc st) hq (encoded st hs)
      (prep q st) (Foundations.Cascade.ForwardReduction.hostAnswer n V) O post (prepare q st hq hs) (stageBound q st hq hs)
      (fun z _ => Foundations.Cascade.ForwardReduction.host_run n V z.1) (by
        intro z hz
        rw [List.take_of_length_le (hlen z.1),finish q st hq hs z hz _ (hlen z.1)]
        simp [post,PMF.map_comp,Function.comp_def])
    change FwdRuns O (routine M A.time E n k) (layout q [] (enc st)) _
    apply Eq.mp _ hh
    congr 1
    funext u
    simp only [joint,sim,← step V hV o q st hq hs,post,PMF.map_comp,PMF.map_bind,Function.comp_def]
    rfl
  have hi := runWith_fwdMachine (fun _ : Fin 1 => ForwardCost.handler X) A (enc st₀) (ForwardCost.handler X).time k
    O enc Inv joint (fun _ => le_rfl) hr (by
      intro o q st u hq hs y hy
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      rw [show sim (o,q) st = _ from (step V hV o q st hq hs).symm] at hz
      obtain ⟨v,hv,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
      exact preserve q st hq hs v hv _ (hlen v.1) z hz) st₀ init rfl X.pw ()
  rw [fixed,Machine.runWith_fixInput]
  change ((fwdMachine (fun _ : Fin 1 => ForwardCost.handler X) A (enc st₀) (ForwardCost.handler X).time k).runWith O X.pw ()).map Prod.fst = _
  rw [hi,PMF.map_comp]
  have hm := ProbOracleComp.runWith_map_state joint sim Prod.fst (by
    intro q t
    simp [joint,PMF.map_comp,Function.comp_def]
    exact PMF.map_id _) (A.machine.runOracle A.time X.pw) (st₀,())
  have hh := congrArg (PMF.map Prod.fst) hm
  rw [PMF.map_comp] at hh
  exact hh

end
end Foundations.SuffixFixedForward
