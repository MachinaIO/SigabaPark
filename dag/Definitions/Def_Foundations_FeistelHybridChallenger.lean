import Definitions.Def_Foundations_FeistelHybridDriver

namespace Foundations.FeistelHybridChallenger
open SigabaNeo SigabaNeo.Tape Cslib Turing MRoutine ElGamalM EtMM EtMR CTRR
open FeistelHybridRounds (W next oracle)
open FeistelHybridDriver (handler time phases output)

noncomputable def handlers (n : ℕ) : Fin 1 → Relay.FwdRoutine (42+mTapes Mc0+3) 3 :=
  fun _ => fwdF (handler n) (time n)

noncomputable def machine (n : ℕ) (A : Machine 1) :=
  InlineFwd.fwdMachine (handlers n) A [true] (time n) (n+n)

noncomputable def factor (n : ℕ) :=
  InlineFwd.fwdFactor0 (handlers n) (time n) (n+n) 1 * InlineFwd.wsFactor 1

theorem cost (n : ℕ) (A : Machine 1) : (machine n A).cost ≤ factor n*A.cost :=
  InlineFwd.cost_fwdMachine_le ..

noncomputable def outer (n : ℕ) (f : Fin 3 → W → W) (q : Fin 1 × W) (u : Unit) :=
  PMF.pure (output n f q.2,u)

theorem run (n : ℕ) (hn : 0<n) (f : Fin 3 → W → W)
    (hf : ∀ (j : Fin 3) (x : W),x.length=n → (f j x).length=n)
    (A : Machine 1) (x : W) :
    (machine n A).runWith (oracle f) x () = A.runWith (outer n f) x () := by
  let joined := fun (q : Fin 1 × W) (s : Unit × Unit) => PMF.pure (output n f q.2,(),s.2)
  have route (o : Fin 1) (q : W) (s : Unit) :
      Relay.FwdRuns (oracle f) (handlers n o) (Inline.layout q [] [true])
        (fun t => (joined (o,q) (s,t)).map fun z => (Inline.layout q z.1 [true],z.2.2)) := by
    simp only [layout_G (Mc := Mc0)]
    have h := fwdRuns_of_sruns (oracle f) _ _ (phases n hn) (G Mc0 q (lv [] [true])) ⟨q,rfl⟩
    simpa only [handlers,joined,PMF.pure_map,FeistelHybridDriver.law n hn f hf q] using h
  rw [machine,InlineFwd.runWith_fwdMachine (handlers n) A [true] (time n) (n+n) (oracle f)
    (fun _ : Unit => [true]) (fun _ => True) joined (fun _ => le_rfl)
    (fun o q s _ _ => route o q s) (by
      intro o q s t _ _ z hz
      simp only [joined,PMF.mem_support_pure_iff] at hz
      subst z;refine ⟨trivial,?_⟩
      by_cases h : q.length=n+n <;> simp [output,next,h]) () trivial rfl]
  exact ProbOracleComp.runWith_map_state joined (outer n f) Prod.snd
    (fun q s => by simp [joined,outer]) _ ((),())

end Foundations.FeistelHybridChallenger
