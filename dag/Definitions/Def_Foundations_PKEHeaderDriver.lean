import Definitions.Def_Foundations_PKEHeaderExperiment
import Definitions.Def_Foundations_PKE_HybridBootstrap
import Definitions.Def_Foundations_QFetchU
import Definitions.Def_Foundations_ThresholdOracleClock

/-! The four-channel driver submits the source public view before fetching the
target public view with the same generated key. A clocked copy preserves the
original adversary's answer on both halting and timeout paths. -/
namespace Foundations.PKE.HeaderDriver
open SigabaNeo Cslib HeaderRelay AuthenticatedHeader
abbrev Word := List Bool

noncomputable def driver (V N : ℕ) (A : Machine 2) : Machine 4 :=
  InSubmit.submit (ThresholdOracleClock.machine (QFetchU.machine [] N A)) V

noncomputable def dispatch {S : Type} (init : Word → S → S) (fetch : S → Word)
    (O : Fin 2 × Word → StateT S PMF Word) : Fin 4 × Word → StateT S PMF Word := fun (i,w) =>
  Fin.lastCases (fun s => PMF.pure ([],init w s))
    (fun j => Fin.lastCases (fun s => PMF.pure (fetch s,s)) (fun k => O (k,w)) j) i

theorem law {S : Type} (V N : ℕ) (A : Machine 2) (init : Word → S → S) (fetch : S → Word)
    (O : Fin 2 × Word → StateT S PMF Word) (x : Word) (s : S)
    (hx : x.length≤V) (hf : (fetch (init x s)).length≤N) :
    (driver V N A).runWith (dispatch init fetch O) x s = A.runWith O (fetch (init x s)) (init x s) := by
  let J := dispatch init fetch O
  let R := fun q : Fin 3 × Word => J (q.1.castSucc,q.2)
  have last : R (Fin.last 2,[]) (init x s) = PMF.pure (fetch (init x s),init x s) := by simp only [R,J,dispatch,Fin.lastCases_last,Fin.lastCases_castSucc]
  have sub : J (Fin.last 3,x) s = PMF.pure ([],init x s) := by simp only [J,dispatch,Fin.lastCases_last]
  change (driver V N A).runWith J x s = _
  rw [driver,InSubmit.runWith_submit_le _ _ J x hx _ (fun r _ => ThresholdOracleClock.halts _ _ _ _),
    sub,PMF.pure_bind,ThresholdOracleClock.law]
  change (QFetchU.machine [] N A).runWith R x (init x s)=_
  rw [QFetchU.machine_law,last,PMF.pure_bind]
  · congr 1
    funext q; simp only [R,J,dispatch,Fin.lastCases_last,Fin.lastCases_castSucc]
  · intro r hr
    rw [last,PMF.mem_support_pure_iff] at hr
    exact hr ▸ hf

theorem public_view (p src : Params) (I : Impl sig) (A : Machine 2)
    {S : Type} (init : Word → S → S) (fetch : S → Word) (O : Fin 2 × Word → StateT S PMF Word)
    (s : S) (k : Word × Word) (hk : k∈(keyGen src I).support)
    (he : fetch (init (view src k.1) s) = view p k.1) :
    (driver (HybridRelay.viewCap src I) (HybridRelay.viewCap p I) A).runWith (dispatch init fetch O)
      (view src k.1) s = A.runWith O (view p k.1) (init (view src k.1) s) := by
  have hs := HybridRelay.view_le src I k hk
  have ht : (view p k.1).length≤HybridRelay.viewCap p I := by
    simp [view,HybridRelay.viewCap,ElGamalR.length_encodeTuple] at hs ⊢
    omega
  rw [law _ _ _ _ _ _ _ _ hs (he ▸ ht),he]

theorem cost_uniform : ∃ K e : ℕ, ∀ V N (A : Machine 2),
    (driver V N A).cost ≤ K*(V+N+A.cost+1)^e := by
  refine ⟨100000,6,?_⟩
  intro V N A
  let B := QFetchU.machine [] N A
  have h := InSubmit.cost_submit_le (ThresholdOracleClock.machine B) V
  have c := ThresholdOracleClock.cost B
  have f := QFetchU.machine_cost [] N A
  have ht : B.time=A.time+1 := by simp [B,QFetchU.machine,Machine.time_ofPTMOps]
  have hA : A.time≤A.cost := by unfold Machine.cost;omega
  apply h.trans
  apply (Nat.mul_le_mul_left _ c).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ f)).trans
  simp only [ht,InSubmit.subFactor,QFetchU.factor,List.length_nil,Nat.zero_add]
  calc
    _ ≤ (2*V+39)*(2*(A.cost+1+2)^2*((0+2+3*(N+3)*(7+(N+3)))*A.cost)) := by gcongr
    _ ≤ _ := by ring_nf;omega

end Foundations.PKE.HeaderDriver
