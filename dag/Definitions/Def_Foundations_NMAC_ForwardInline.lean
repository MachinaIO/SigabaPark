import Definitions.Def_Foundations_NMAC_ForwardLaw
import Definitions.Def_Foundations_InlineForward

/-! # Inlining the NMAC outer-PRF handler

The adversary runs on the NMAC parameter word. A saved key is represented
by its frame, so the initially empty store also works for zero-bit keys. -/
namespace Foundations.NMAC.Forward
open SigabaNeo SigabaNeo.Inline Cslib Turing MultiTapeMachine Foundations.Relay Foundations.InlineFwd

def encodeKey : Option (List Bool) → List Bool
  | none => []
  | some a => MultiTapeTM.frame a

def good (k : ℕ) : Option (List Bool) → Prop
  | none => True
  | some a => a.length = k

noncomputable def joint (k T : ℕ) (h : List Bool → List Bool → List Bool)
    (q : Fin 1 × List Bool) (s : Option (List Bool) × Unit) :=
  (lazyO k T h q s.1).map fun z => (z.1,(z.2,s.2))

theorem joint_inv (k T : ℕ) (h : List Bool → List Bool → List Bool)
    (q : Fin 1 × List Bool) (s : Option (List Bool) × Unit) (hs : good k s.1)
    (r) (hr : r ∈ (joint k T h q s).support) : good k r.2.1 ∧ r.1.length ≤ T := by
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  refine ⟨?_,List.length_take_le ..⟩
  cases hs' : s.1 with
  | none =>
    rw [hs',keys] at ha
    exact BitString.length_of_mem_support_uniformList ha
  | some b =>
    rw [hs',keys,PMF.mem_support_pure_iff] at ha
    subst a
    rwa [hs'] at hs

noncomputable def machine {m : ℕ} (R : FwdRoutine (m+3) 1) (A : Machine 1) (pw : List Bool) :=
  (fwdMachine (fun _ : Fin 1 => R) A [] R.time A.time).fixInput pw

theorem red1 {m : ℕ} (R : FwdRoutine (m+3) 1) (s k n ell s' : ℕ) (pad : List Bool)
    (F : List Bool → List Bool → List Bool) (A : Machine 1)
    (hr : ∀ (V : List Bool → List Bool) (o : Fin 1) (q : List Bool) (st : Option (List Bool)),
      q.length ≤ A.time → good k st →
      FwdRuns (PRF.evalOracle n (fun x => PMF.pure (V x))) R (layout q [] (encodeKey st))
        (fun u => (joint k A.time (answer (pN s k n ell s') pad F V) (o,q) (st,u)).map
          (fun r => (layout q r.1 (encodeKey r.2.1),r.2.2)))) :
    Red1Law s k n ell s' pad F A (machine R A (PrefixFreePRF.paramsWord (pN s k n ell s'))) := by
  intro V
  let pw := PrefixFreePRF.paramsWord (pN s k n ell s')
  let h := answer (pN s k n ell s') pad F V
  let Oj := joint k A.time h
  have hin (o : Fin 1) (b : List Bool) (st : Option (List Bool)) (t : Unit)
      (_ : b.length ≤ A.time) (hg : good k st) (r) (hy : r ∈ (Oj (o,b) (st,t)).support) :=
    joint_inv k A.time h (o,b) (st,t) hg r hy
  have hi := runWith_fwdMachine (fun _ : Fin 1 => R) A [] R.time A.time
    (PRF.evalOracle n (fun x => PMF.pure (V x))) encodeKey (good k) Oj
    (fun _ => le_rfl) (hr V) hin none trivial rfl pw ()
  rw [machine,Machine.runWith_fixInput,hi,PMF.map_comp,← vlOut_lazy]
  have hh := ProbOracleComp.runWith_map_state Oj (lazyO k A.time h) Prod.fst
    (fun q st => by
      simp [Oj,joint,PMF.map_comp,Function.comp_def]
      exact PMF.map_id _)
    (A.machine.runOracle A.time pw) (none,())
  have he := congrArg (PMF.map Prod.fst) hh
  rw [PMF.map_comp] at he
  exact he

theorem cost_machine {m : ℕ} (R : FwdRoutine (m+3) 1) (A : Machine 1) (pw : List Bool) :
    (machine R A pw).cost ≤ (pw.length+2)*(pw.length+3) *
      (fwdFactor0 (fun _ : Fin 1 => R) R.time A.time 0 * wsFactor 0 * A.cost) :=
  (HMAC.RedInput.nmacRed_cost pw _).trans (Nat.mul_le_mul_left _ (cost_fwdMachine_le _ ..))

end Foundations.NMAC.Forward
