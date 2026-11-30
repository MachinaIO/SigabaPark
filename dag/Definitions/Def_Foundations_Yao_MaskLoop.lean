import Definitions.Def_Foundations_MerkleDamgard_LoopMachines
import Definitions.Def_Foundations_Yao_LawsC
import Definitions.Def_Foundations_Impl_GGM_HMain

/-!
# Batched PRF calls for Yao garbling

The input is a queue of framed PRF-machine requests. MachineLoop runs the first
request and a four-tape program moves its raw output to the rear of the queue.
A well-formed PRF with nonempty output writes exactly its framed mask, so after
one round per request the final machine receives the masks in their original order.
-/

namespace Foundations.Yao.MaskLoop

open SigabaNeo SigabaNeo.Tape Cslib Turing MultiTapeTM

def rotateProg : XProg 4 := .prog (.seq Prog.unfrP MLoop.appP)

theorem rotateWF : rotateProg.WF := ⟨Prog.wf_unfrP, MLoop.wf_appP⟩

theorem rotateCF : rotateProg.CoinFree := rfl

def rotateClock (B : ℕ) : ℕ :=
  (2 * B + 2) + (Prog.unfrT B + MLoop.appTime (2 * B)) + (2 * (2 * (2 * B)) + 2)

noncomputable def rotateM (B : ℕ) : Machine := Kit.machineC rotateProg 0 0 (rotateClock B)

theorem run_rotateM (B : ℕ) (raw rest : List Bool) (hb : (frame raw ++ rest).length ≤ B) :
    (rotateM B).run (frame raw ++ rest) = PMF.pure (rest ++ raw) := by
  have hc := Kit.totalTimeT_le (Kit.xubp_prog ((Prog.ubp_unfrP B).seq (MLoop.ubp_appP (2*B))))
    (0 : Fin 4) 0
  rw [rotateM, Kit.run_machineC _ rotateWF _ _ (n := B) (by simpa [rotateClock, rotateProg,
    ] using hc) _ hb, Kit.law_eq_run_flat_of_coinFree _ rotateCF, PMF.pure_map]
  simp only [rotateProg, XProg.flat, Prog.run_seq]
  rw [Prog.run_unfrP _ raw rest (by simp [inputStore]) (by simp [inputStore]),
    MLoop.appP, Prog.run_appT (by decide) (by decide) (by decide)]
  simp [inputStore]

abbrev Job := List Bool × List Bool

/-- A job specifies a raw machine input and the decoded mask expected in reply. -/
def budget (jobs : List Job) : ℕ :=
  (jobs.map fun q => max (frame q.1).length (frame (frame q.2)).length).sum

private theorem enc_append (xs ys : List (List Bool)) :
    encodeTuple (xs ++ ys) = encodeTuple xs ++ encodeTuple ys := by
  induction xs with
  | nil => simp [Prog.encodeTuple_nil]
  | cons a xs ih => simp [Prog.encodeTuple_cons, ih, List.append_assoc]

private theorem queue_length (jobs : List Job) :
    (encodeTuple (jobs.map Prod.fst)).length ≤ budget jobs := by
  induction jobs with
  | nil => simp [budget, Prog.encodeTuple_nil]
  | cons q qs ih =>
    simp only [List.map_cons, Prog.encodeTuple_cons, List.length_append]
    exact Nat.add_le_add (le_max_left _ _) ih

private noncomputable def tick (M : Machine) (B : ℕ) (x : List Bool) : PMF (List Bool) :=
  (M.run (unframe x)).bind fun raw => (rotateM B).run (frame raw ++ dropFrame x)

private def Ready (M : Machine) (B : ℕ) : ℕ → List Bool → Prop
  | 0, _ => True
  | j+1, x => ∃ u rest, x = frame u ++ rest ∧ ∀ y ∈ (tick M B x).support, Ready M B j y

private theorem simulate (M : Machine) (B : ℕ) (jobs : List Job) (acc : List Bool)
    (hr : ∀ q ∈ jobs, M.run q.1 = PMF.pure (frame q.2))
    (hb : budget jobs + acc.length ≤ B) :
    let x := encodeTuple (jobs.map Prod.fst) ++ acc
    Ready M B jobs.length x ∧ Iterate.kpow (tick M B) jobs.length x =
      PMF.pure (acc ++ encodeTuple (jobs.map Prod.snd)) := by
  induction jobs generalizing acc with
  | nil => simp [Ready, Iterate.kpow, Prog.encodeTuple_nil]
  | cons q qs ih =>
    let rest := encodeTuple (qs.map Prod.fst) ++ acc
    have hc : max (frame q.1).length (frame (frame q.2)).length + budget qs + acc.length ≤ B := hb
    have hlen := queue_length qs
    have hm := le_max_right (frame q.1).length (frame (frame q.2)).length
    have hin : (frame (frame q.2) ++ rest).length ≤ B := by
      simp only [rest, List.length_append]
      omega
    have hstep : tick M B (frame q.1 ++ rest) = PMF.pure (rest ++ frame q.2) := by
      simp only [tick, unframe_frame_append, dropFrame_frame_append, hr q (by simp), PMF.pure_bind]
      exact run_rotateM _ _ _ hin
    have hn := ih (acc ++ frame q.2) (fun t ht => hr t (by simp [ht])) (by
      simp only [List.length_append]
      have hlen' : (frame q.2).length ≤ (frame (frame q.2)).length := by
        rw [length_frame (frame q.2)]; omega
      omega)
    simp only [List.map_cons, Prog.encodeTuple_cons, List.length_cons, List.append_assoc] at hn ⊢
    change Ready M B (qs.length + 1) (frame q.1 ++ rest) ∧
      Iterate.kpow (tick M B) (qs.length + 1) (frame q.1 ++ rest) = _
    refine ⟨⟨q.1, rest, rfl, ?_⟩, ?_⟩
    · intro y hy
      rw [hstep, PMF.mem_support_pure_iff] at hy
      simpa [hy, rest, List.append_assoc] using hn.1
    · simp only [Iterate.kpow, hstep, PMF.pure_bind]
      simpa [rest, List.append_assoc] using hn.2

/-- One shared copy of the PRF machine, one round per job, then the continuation. -/
noncomputable def machine (M Q : Machine) (B K : ℕ) :=
  MLoop.loopMachine M (rotateM B) Q B K

theorem run_machine_acc (M Q : Machine) (B : ℕ) (jobs : List Job) (acc : List Bool)
    (hr : ∀ q ∈ jobs, M.run q.1 = PMF.pure (frame q.2)) (hb : budget jobs + acc.length ≤ B) :
    (machine M Q B jobs.length).run (encodeTuple (jobs.map Prod.fst) ++ acc) =
      Q.run (acc ++ encodeTuple (jobs.map Prod.snd)) := by
  have h := simulate M B jobs acc hr hb
  have hx : (encodeTuple (jobs.map Prod.fst) ++ acc).length ≤ B := by
    rw [List.length_append]
    exact (Nat.add_le_add_right (queue_length jobs) _).trans hb
  rw [machine, MLoop.run_loopMachine (tick M B) (Ready M B) (fun j x hx => by
    obtain ⟨u,rest,rfl,_⟩ := hx
    exact ⟨u,rest,rfl, by simp [tick]⟩) (fun j x hx => by
    obtain ⟨_,_,_,hs⟩ := hx
    exact hs) B _ _ h.1 hx, h.2, PMF.pure_bind]

theorem run_machine (M Q : Machine) (B : ℕ) (jobs : List Job)
    (hr : ∀ q ∈ jobs, M.run q.1 = PMF.pure (frame q.2)) (hb : budget jobs ≤ B) :
    (machine M Q B jobs.length).run (encodeTuple (jobs.map Prod.fst)) =
      Q.run (encodeTuple (jobs.map Prod.snd)) := by
  simpa using run_machine_acc M Q B jobs [] hr (by simpa using hb)

theorem deterministic_machine (M Q : Machine) (hM : M.Deterministic) (hQ : Q.Deterministic)
    (B K : ℕ) : (machine M Q B K).Deterministic :=
  MLoop.deterministic_loopMachine _ _ _ hM (Kit.deterministic_machineC _ rotateCF _ _ _) hQ B K

theorem raw_prf {k κ ι : ℕ} {g : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) g F) (hw : PRF.WellFormed (prfParams k κ ι) g)
    (a z : List Bool) (ha : a.length = κ) (hz : z.length = ι + 3) :
    (g.machine PRF.Alg.eval).run (encodeTuple [PRF.paramsWord (prfParams k κ ι), a,z]) =
      PMF.pure (frame (F a z)) := by
  have he := hc a z ha hz
  rw [show PRF.eval (prfParams k κ ι) g a z = _ from Glue.out1_eq_map g PRF.Alg.eval rfl _ _] at he
  have hl := fLen_of hc hw a z ha hz
  refine (PMF.map_id _).symm.trans (Glue.map_eq_pure_of_support _ id _ ?_)
  intro w hm
  have hy : StreamCipher.dec1 w ∈ (PMF.pure (F a z)).support := by
    rw [← he]; exact (PMF.mem_support_map_iff ..).mpr ⟨w,hm,rfl⟩
  rw [PMF.mem_support_pure_iff] at hy
  exact MerkleDamgard.MDL.eq_frame_of_decode w _ hy (fun h => by simp [h] at hl)


/-- The explicit polynomial for the batch loop. Only the fixed rotate program appears
in the description term; the number of requests affects the clock and counter. -/
theorem cost_machine_le (M Q : Machine) (B K : ℕ) :
    (machine M Q B K).cost ≤ GGMHM.KL * (B + K + (rotateClock B +
      6 * (rotateProg.size + 4) * 3 ^ 4 * 3 ^ 0 * Machine.entryBits 4 (rotateProg.size + 4) 0) +
        Q.cost + 1) ^ 8 * M.cost ^ 6 := by
  apply (MLoop.cost_loopMachine_le_pow M (rotateM B) Q B K).trans
  have h := GGMHM.loopC_le (rotateM B) Q B K
  rw [rotateM, Kit.cost_machineC] at h
  exact Nat.mul_le_mul_right _ h

open Garbling

/-- Queries for a single gate. Each of the four type-indexed rows uses the two keys
at the same wires and points as the two mask terms of Yao.row. -/
def gateCalls {p : Params} {κ : ℕ} (ι j : ℕ) (ρ : Rand p κ) (g : ℕ × ℕ) :
    List (List Bool × List Bool) :=
  [(false,false), (false,true), (true,false), (true,true)].flatMap fun ab =>
    let a := ab.1
    let b := ab.2
    let w := rd p.inputs j g.1
    let w' := rd p.inputs j g.2
    [(kOf ρ w (xor a (rOf ρ w)), pt ι j a b false),
     (kOf ρ w' (xor b (rOf ρ w')), pt ι j a b true)]

def calls {p : Params} {κ : ℕ} (ι : ℕ) (ρ : Rand p κ) : ℕ → GateList → List (List Bool × List Bool)
  | _, [] => []
  | j, g :: gs => gateCalls ι j ρ g ++ calls ι ρ (j+1) gs

theorem length_calls {p : Params} {κ : ℕ} (ι : ℕ) (ρ : Rand p κ) (gs : GateList) (j : ℕ) :
    (calls ι ρ j gs).length = 8 * gs.length := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih =>
    rw [calls, List.length_append, ih]
    change 8 + 8 * gs.length = 8 * (gs.length + 1)
    omega

theorem lengths_calls {p : Params} {κ : ℕ} (ι : ℕ) (ρ : Rand p κ) (gs : GateList) (j : ℕ)
    (hj : j + gs.length ≤ p.gates) :
    ∀ u ∈ calls ι ρ j gs, u.1.length = κ ∧ u.2.length = ι + 3 := by
  induction gs generalizing j with
  | nil => simp [calls]
  | cons g gs ih =>
    simp only [List.length_cons] at hj
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · obtain ⟨ab, _, hab⟩ := List.mem_flatMap.mp h
      have hrd (t : ℕ) : rd p.inputs j t < nW p := by
        have ht := rd_lt p.inputs j t
        unfold nW
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl <;> exact ⟨length_kOf ρ (hrd _) _, length_pt ..⟩
    · exact ih (j+1) (by omega) u h

/-- Each query frame contains the parameter word, key, and domain-separated point. -/
def job (pw : List Bool) (F : List Bool → List Bool → List Bool)
    (q : List Bool × List Bool) : Job := (encodeTuple [pw,q.1,q.2], F q.1 q.2)

def callBound (k κ ι : ℕ) : ℕ :=
  let pw := PRF.paramsWord (prfParams k κ ι)
  max (2 * (2*pw.length + 2*κ + 2*(ι+3) + 3) + 1) (2 * (2*(κ+1)+1) + 1)

theorem budget_calls {p : Params} {κ : ℕ} (k ι : ℕ) (F : List Bool → List Bool → List Bool)
    (hF : FLen ι κ F) (ρ : Rand p κ) (f : Circuit) (hf : IsCircuit p f) :
    budget ((calls ι ρ 0 f.gates).map (job (PRF.paramsWord (prfParams k κ ι)) F)) ≤
      (8 * p.gates) * callBound k κ ι := by
  let qs := calls ι ρ 0 f.gates
  have hlen : qs.length = 8 * p.gates := by rw [length_calls, hf.1]
  rw [← hlen]
  unfold budget
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ (callBound k κ ι) ?_).trans (le_of_eq ?_)
  rotate_left
  · simp [qs, nsmul_eq_mul]
  intro b hb
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hk,hz⟩ := lengths_calls ι ρ f.gates 0 (by simp [hf.1]) q hq
  simp only [Function.comp_apply, job, length_frame, PRFMAC.length_three, hk, hz,
    hF _ _ hk hz, callBound, le_refl]

/-- The continuation receives exactly eight framed PRF masks per gate, in table-row
order, when started on the serialized requests for the circuit and randomness. -/
theorem run_garble_masks {p : Params} {k κ ι : ℕ} (g : Impl PRF.sig)
    (F : List Bool → List Bool → List Bool) (hc : PRFComputes (prfParams k κ ι) g F)
    (hw : PRF.WellFormed (prfParams k κ ι) g) (f : Circuit) (hf : IsCircuit p f)
    (ρ : Rand p κ) (Q : Machine) :
    let jobs := (calls ι ρ 0 f.gates).map (job (PRF.paramsWord (prfParams k κ ι)) F)
    (machine (g.machine PRF.Alg.eval) Q ((8*p.gates)*callBound k κ ι) (8*p.gates)).run
      (encodeTuple (jobs.map Prod.fst)) = Q.run (encodeTuple (jobs.map Prod.snd)) := by
  intro jobs
  have hlen : jobs.length = 8 * p.gates := by simp [jobs, length_calls, hf.1]
  rw [← hlen]
  apply run_machine
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hk,hz⟩ := lengths_calls ι ρ f.gates 0 (by simp [hf.1]) u hu
    exact raw_prf hc hw _ _ hk hz
  · rw [hlen]
    exact budget_calls k ι F (fLen_of hc hw) ρ f hf

end Foundations.Yao.MaskLoop

