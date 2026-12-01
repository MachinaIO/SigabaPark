import Definitions.Def_Foundations_FSSigningBudget
import Definitions.Def_Foundations_FSPhysicalForkCost

/-! # Native ROM signature fork starting from a sampled signing bank
The initial tape samples the guest's private coins and all simulated signing
responses once. It reuses that serialized state in both passes and independently
resamples the challenge suffix. The only guest interface is the named, fixed-coin
single-pass law on supported banks. -/
namespace Foundations.FSBankFork
open Cslib SigabaNeo ROM SigmaProtocol SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM Probability
open FSSignatureReplay
noncomputable def seed (n k : ℕ) := parseCM [1] k (frmL 41 (4*n+4) [1,38]) (4*n+4) (4*n+4)
theorem seeded (n k : ℕ) (key : Word) (hk : key.length≤n) (hlen : k≤n) :
    (seed n k).run (encodeTuple [key])=(uniformWord k).map (fun s => encodeTuple [key,s]) := by
  rw [seed,run_parseCM _ (by unfold Reserved;decide) _ _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
    (by simp;omega) (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  apply Probability.PMF.map_congr_on_support;intro c hc
  have := BitString.length_of_mem_support_uniformList hc
  rw [run_frmL_full _ _ [1,38] _ (by decide) (by decide) (by simp [ld,updApp,Function.update_apply];omega)]
  simp [clrL,ld,updApp,Function.update_apply]
noncomputable def box (n : ℕ) := pM (frmL 41 n [0]) n
theorem boxed (n : ℕ) (w : Word) (fit : w.length≤n) : (box n).run w=PMF.pure (encodeTuple [w]) := by
  rw [box,run_pM _ (lf_frmL ..) (cf_frmL ..) _ _ fit,run_frmL_full _ _ [0] _ (by decide) (by decide) (by simpa [inputStore])]
  simp [clrL,inputStore]
noncomputable def pipeline (m guest : Machine) (r ℓ : ℕ) :=
  m.andThenLin ((box m.time).andThenLin (FSPhysicalFork.machine m.time r ℓ guest))
private theorem pipeline_run (m guest : Machine) (r ℓ : ℕ) (x : Word) (alg : Word → FSPhysicalFork.V r ℓ → FSPhysicalFork.Row r)
    (ok : ∀ s∈(m.run x).support,FSPhysicalFork.Ready guest alg s) :
    (pipeline m guest r ℓ).run x=(m.run x).bind (fun s => (Forking.fork (PMF.pure s) alg).map FSPhysicalFork.extracted) := by
  rw [pipeline,Machine.run_andThenLin]
  apply Probability.PMF.bind_congr_on_support;intro s hs
  have fit := ElGamalM.length_le_time_of_mem _ _ _ hs
  rw [Machine.run_andThenLin,boxed _ _ fit,PMF.pure_bind,FSPhysicalFork.law _ _ _ _ fit (ok s hs)]
noncomputable def machine (sim guest : Machine) (n t ℓ : ℕ) :=
  (seed (4*n+2) t).andThenLin (pipeline (FSSigningBank.bankM (FSSimPacket.sampler sim n ℓ) n t) guest (t+1) ℓ)
private theorem afterSeed (S K : Machine) (x : Word) (D : PMF Word) (pre : Word → Word) (post : Word → PMF Word)
    (hf : S.run x=D.map pre) (hk : ∀ c∈D.support,K.run (pre c)=post c) :
    (S.andThenLin K).run x=D.bind post := by
  rw [Machine.run_andThenLin,hf,PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support _ _ _ hk

private theorem transport {β : Type} {r ℓ : ℕ} (D : PMF Word) (Q : PMF β) (decode : Word → β)
    (alg : β → FSPhysicalFork.V r ℓ → FSPhysicalFork.Row r) (law : D.map decode=Q) :
    D.bind (fun s => (Forking.fork (PMF.pure s) (fun raw => alg (decode raw))).map FSPhysicalFork.extracted)=
      Q.bind (fun b => (Forking.fork (PMF.pure b) alg).map FSPhysicalFork.extracted) := by
  rw [←law,PMF.bind_map]
  apply congrArg (PMF.bind _);funext s
  simp only [Function.comp_apply,Forking.fork,Probability.PMF.monad_bind_eq_bind,PMF.pure_bind]

theorem reduction {r ℓ : ℕ} {β : Type} (S B G : Machine) (x : Word) (D : PMF Word)
    (Q : PMF β) (pre : Word → Word) (decode : Word → β)
    (alg : Word → β → FSPhysicalFork.V r ℓ → FSPhysicalFork.Row r)
    (first : S.run x = D.map pre)
    (bank : ∀ c ∈ D.support,(B.run (pre c)).map decode=Q)
    (ready : ∀ c ∈ D.support,∀ s ∈ (B.run (pre c)).support,
        FSPhysicalFork.Ready G (fun raw => alg c (decode raw)) s) :
    (S.andThenLin (pipeline B G r ℓ)).run x=D.bind (fun c => Q.bind
      (fun b => (Forking.fork (PMF.pure b) (alg c)).map FSPhysicalFork.extracted)) := by
  apply afterSeed S (pipeline B G r ℓ) x D pre _ first
  intro c hc
  exact (pipeline_run B G r ℓ (pre c) (fun raw => alg c (decode raw)) (ready c hc)).trans
    (transport (B.run (pre c)) Q decode (alg c) (bank c hc))
end Foundations.FSBankFork
