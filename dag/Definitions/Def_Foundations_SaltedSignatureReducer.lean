import Definitions.Def_Foundations_SaltedPostChannel
import Definitions.Def_Foundations_ThresholdOracleClock
import Definitions.Def_Foundations_Yao_AuthRedInstall

/-! # A one-channel machine reducing a salted forgery to a base signature

The attacker runs under its original clock. A signing request is routed to
the external signature host, and the final output (including at timeout)
goes through the closed forgery extractor. Both routines share a tape bank. -/
namespace Foundations.SaltedSignatureReducer
open SigabaNeo Cslib MRoutine EtMR
open SaltedSignatureTape (W)
open SaltedForwardMachine (width joint)
open Yao.AuthRedInstall (reserve run_reserve)

noncomputable def driver (A : Machine 1) (P : Machine) := OutQ.outQuery (ThresholdOracleClock.machine A) P.time
def bank (M P : Machine) := M.tapes + P.tapes
noncomputable def left (M P : Machine) := reserve M (bank M P) (Nat.le_add_right ..)
noncomputable def right (M P : Machine) := reserve P (bank M P) (Nat.le_add_left ..)

noncomputable def handlers (M P : Machine) (lens : List ℕ) (T lim : ℕ) :
    Fin 2 → Relay.FwdRoutine (nT (left M P)) 1 :=
  Fin.cases (SaltedForwardMachine.handler (left M P) lens T lim)
    (fun _ => SaltedPostChannel.port (right M P) T)

noncomputable def machine (A : Machine 1) (M P : Machine) (lens : List ℕ) (lim : ℕ) :=
  let D := driver A P
  let H := handlers M P lens D.time lim
  InlineFwd.fwdMachine H D [] (∑ i,(H i).time) (4*(width M lim+1)+P.time)

noncomputable def channels {τ : Type} (O : Fin 1 × W → StateT τ PMF W) (draw : W → PMF (W × W))
    (P : Machine) (lens : List ℕ) (lim : ℕ) (q : Fin 2 × W) : StateT (Unit × τ) PMF W :=
  Fin.cases (joint O draw lens lim (0,q.2)) (fun _ st => (P.run q.2).map fun w => (w,st)) q.1

theorem composed {τ : Type} (O : Fin 1 × W → StateT τ PMF W) (A : Machine 1) (M P : Machine)
    (draw : W → PMF (W × W)) (lens : List ℕ) (lim : ℕ)
    (law : ∀ q, q.length≤(driver A P).time → M.run q = (draw q).map fun z => encodeTuple [z.1,z.2])
    (input : W) (s : τ) :
    (machine A M P lens lim).runWith O input s =
      (A.runWith (joint O draw lens lim) input ((),s)).bind fun z =>
        (P.run z.1).map fun w => (w,z.2.2) := by
  let T := (driver A P).time
  let H := handlers M P lens T lim
  let J := channels O draw P lens lim
  have hL (q : W) (hq : q.length≤T) : (left M P).run q = (draw q).map fun z => encodeTuple [z.1,z.2] :=
    (run_reserve ..).trans (law q hq)
  have hP (w : W) (st : Unit × τ) (r : W × Unit × τ) (hr : r∈(J (1,w) st).support) : r.1.length≤P.time := by
    obtain ⟨o,ho,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact MLoop.length_le_time_of_mem_run _ _ _ ho
  have main := InlineFwd.runWith_fwdMachine H (driver A P) [] (∑ i,(H i).time) (4*(width M lim+1)+P.time) O
    (fun _ : Unit => []) (fun _ => True) J
    (fun o => Finset.single_le_sum (fun i _ => Nat.zero_le ((H i).time)) (Finset.mem_univ o))
  have handlersLaw : ∀ o q (st : Unit), q.length≤T → True → Relay.FwdRuns O (H o) (Inline.layout q [] [])
      (fun t => (J (o,q) (st,t)).map fun r => (Inline.layout q r.1 [],r.2.2)) := by
    intro o q st hq _
    fin_cases o
    · exact SaltedForwardMachine.runs O _ draw lens T lim hL q hq
    · have h := SaltedPostChannel.law O (right M P) T q hq
      change Relay.FwdRuns O _ _ (fun t => ((P.run q).map (fun w => (w,(st,t)))).map _) 
      have he : (right M P).run q = P.run q := run_reserve ..
      rw [he] at h
      simp only [PMF.map_comp,Function.comp_def]
      convert h using 1 <;> rfl
  have bounds : ∀ o q (st : Unit) t, q.length≤T → True → ∀ r∈(J (o,q) (st,t)).support,
      True ∧ r.1.length≤4*(width M lim+1)+P.time := by
    intro o q st t hq _ r hr
    refine ⟨trivial,?_⟩
    fin_cases o
    · change r∈(joint O draw lens lim (0,q) (st,t)).support at hr
      by_cases hv : q.length∈lens
      · simp only [joint,hv,ite_true,PMF.mem_support_bind_iff] at hr
        obtain ⟨⟨x,r₁⟩,hd,hh⟩ := hr
        obtain ⟨⟨a,u⟩,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hh
        have hm : encodeTuple [x,r₁] ∈ (M.run q).support := by
          rw [law q hq];exact (PMF.mem_support_map_iff ..).mpr ⟨_,hd,rfl⟩
        have h₂ := (SaltedForwardMachine.fieldBounds M q x r₁ hm).2
        have ha := List.length_take_le lim a
        simp only [PRFMAC.length_two]; unfold width;omega
      · simp [joint,hv] at hr; simp [hr]
    · exact (hP q (st,t) r hr).trans (Nat.le_add_left ..)
  rw [show (machine A M P lens lim).runWith O input s = _ from main handlersLaw bounds () trivial rfl input s]
  have hstep : (fun q : Fin 1 × W => J (q.1.castSucc,q.2)) = joint O draw lens lim := by
    funext q;obtain ⟨o,w⟩ := q;fin_cases o;rfl
  rw [driver,OutQ.runWith_outQuery _ _ _ _ _ (ThresholdOracleClock.halts A _ input ((),s)) hP,hstep,ThresholdOracleClock.law,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro z _
  change ((P.run z.1).map (fun w => (w,z.2))).map _ = _
  rw [PMF.map_comp];rfl

end Foundations.SaltedSignatureReducer
