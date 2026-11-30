import Definitions.Def_Foundations_PKE_HybridBootstrap
import Definitions.Def_Foundations_SchnorrID_LawsVoid

/-!
# The PKE single-challenge machine from four forwarding routines

The reduction is an explicit forwarding inliner around the clocked input-submitting
driver. Its state tape contains the public key, the framed ciphertext tuple and the
countdown. The routine obligations are per-call laws on bounded stores. The wrapper
law and its multiplicative cost accounting are independent of these constructions.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo Cslib

def stateWord (j : ℕ) (s : Private) : List Bool :=
  encodeTuple [schedule j s.2.length, encodeTuple s.2, s.1]

def bounded (p : Params) (impl : Impl sig) (T : ℕ) (s : Private) : Prop :=
  s.1.length ≤ viewCap p impl ∧ s.2.length ≤ T ∧ ∀ c ∈ s.2, c.length ≤ cost impl + 1

theorem joint_bounded (p : Params) (impl : Impl sig) (j T : ℕ) (pk sk : List Bool) (b : Bool)
    (q : Fin 4 × List Bool) (s : Private) (t : History) (hs : bounded p impl T s)
    (r : List Bool × Private × History)
    (hr : r ∈ (joint p impl j T (ccaOracle p impl true b pk sk) q (s, t)).support) :
    bounded p impl T r.2.1 ∧ r.1.length ≤ cost impl + 1 := by
  unfold joint at hr
  split at hr
  next h =>
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    let O := ccaOracle p impl true b pk sk
    let q' : Fin 2 × List Bool := (⟨q.1.val, h⟩, q.2)
    have ha := capped_answer p impl s.1 j T O (host_bound p impl pk sk b) q' (s.2, t) v hv
    refine ⟨⟨hs.1, capped_length p impl s.1 j T O q' (s.2, t) hs.2.1 v hv, ?_⟩, ha⟩
    unfold capped at hv
    split at hv
    · rcases handler_growth p impl s.1 j O q' (s.2, t) v hv with he | he
      · change ∀ c ∈ v.2.1, _
        rw [he]; exact hs.2.2
      · change ∀ c ∈ v.2.1, _
        rw [he]
        intro c hc
        obtain hc | hc := List.mem_append.mp hc
        · exact hs.2.2 c hc
        · simpa using (List.mem_singleton.mp hc) ▸ ha
    · obtain rfl : v = ([], s.2, t) := by simpa using hv
      exact hs.2.2
  · split at hr
    · have he : r = ([], (readKey (q.2.take (viewCap p impl)), []), t) := by simpa using hr
      rw [he]
      have hk := SchnorrID.length_getD_decodeTuple_le 2 1 (q.2.take (viewCap p impl))
      exact ⟨⟨hk.trans (List.length_take_le ..), by simp, by simp⟩, by simp⟩
    · obtain rfl : r = ([], s, t) := by simpa using hr
      exact ⟨hs, by simp⟩

/-- The unused clock channel is implemented by a one-state, one-step machine. -/
noncomputable def idle (m : ℕ) : Relay.FwdRoutine (m + 3) 2 :=
  MRoutine.fwdF (Turing.MultiTapePTM.ofDeterministic (Tape.haltTM (m + 3))) 1

theorem idle_realizes {σ : Type} (p : Params) (impl : Impl sig) (j T m : ℕ)
    (O : Fin 2 × List Bool → StateT σ PMF (List Bool)) (w : List Bool) (s : Private) :
    Relay.FwdRuns O (idle m) (Inline.layout w [] (stateWord j s))
      (fun t => (joint p impl j T O (2,w) (s,t)).map
        fun r => (Inline.layout w r.1 (stateWord j r.2.1), r.2.2)) := by
  let M : Turing.MultiTapePTM (m + 3) Bool Unit (Fin 2) :=
    Turing.MultiTapePTM.ofDeterministic (Tape.haltTM _)
  have hr : MRoutine.SRuns M 1 (fun _ => True) (fun a => pure a) :=
    fun a _ => Tape.runsWords_of_runFrom (Tape.haltTM_runFrom [] a [])
  have h := MRoutine.fwdRuns_of_sruns O M 1 hr (Inline.layout w [] (stateWord j s)) trivial
  simpa [idle, M, joint, Fin.last] using h

/-- Per-call construction obligations. The same routines work for both experiment bits
and all key pairs. The clock is separate from the number of states. -/
structure Routines (p : Params) (impl : Impl sig) (A : Machine 2) (j : ℕ) where
  scratch : ℕ
  H : Fin 4 → Relay.FwdRoutine (scratch + 3) 2
  Q : ℕ
  clock : ∀ o, (H o).time ≤ Q
  realizes : ∀ pk sk b o w s, w.length ≤ (driver p impl A).time → bounded p impl A.time s →
    Relay.FwdRuns (ccaOracle p impl true b pk sk) (H o) (Inline.layout w [] (stateWord j s))
      (fun t => (joint p impl j A.time (ccaOracle p impl true b pk sk) (o,w) (s,t)).map
        fun r => (Inline.layout w r.1 (stateWord j r.2.1), r.2.2))

variable {p : Params} {impl : Impl sig} {A : Machine 2} {j : ℕ}

/-- The 1CCA adversary obtained by inlining the routines. -/
noncomputable def machine (R : Routines p impl A j) : Machine 2 :=
  InlineFwd.fwdMachine R.H (driver p impl A) (stateWord j ([], [])) R.Q (cost impl + 1)

theorem machine_law (R : Routines p impl A j) : HybLaw p impl A j (machine R) := by
  apply hybLaw_of_handler
  intro b k hk
  let O := ccaOracle p impl true b k.1 k.2
  rw [machine, InlineFwd.runWith_fwdMachine R.H (driver p impl A) _ R.Q _ O
    (stateWord j) (bounded p impl A.time) (joint p impl j A.time O) R.clock
    (R.realizes k.1 k.2 b) (fun o w s t _ hs r hr =>
      joint_bounded p impl j A.time k.1 k.2 b (o,w) s t hs r hr)
    ([], []) (by simp [bounded]) rfl, driver_law p impl A j k.1 k.2 b (view_le p impl k hk),
    PMF.map_comp]
  rfl

noncomputable def factor (R : Routines p impl A j) : ℕ :=
  let l := (stateWord j ([], [])).length
  InlineFwd.fwdFactor0 R.H R.Q (cost impl + 1) l * InlineFwd.wsFactor l *
    InSubmit.subFactor (viewCap p impl) * HashSignS.clkFactor A.time (cost impl + 1)

theorem machine_cost (R : Routines p impl A j) : (machine R).cost ≤ factor R * A.cost := by
  have h := InlineFwd.cost_fwdMachine_le R.H (driver p impl A) (stateWord j ([], [])) R.Q
    (cost impl + 1)
  have hu := InSubmit.cost_submit_le (HashSignS.clk A A.time (cost impl + 1)) (viewCap p impl)
  have hc := HashSignS.cost_clk_le A A.time (cost impl + 1)
  let k := InlineFwd.fwdFactor0 R.H R.Q (cost impl + 1) (stateWord j ([], [])).length *
    InlineFwd.wsFactor (stateWord j ([], [])).length
  change (machine R).cost ≤ k * InSubmit.subFactor (viewCap p impl) *
    HashSignS.clkFactor A.time (cost impl + 1) * A.cost
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact h.trans (Nat.mul_le_mul_left k (hu.trans (Nat.mul_le_mul_left _ hc)))

end Foundations.PKE.HybridRelay
