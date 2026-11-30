import Definitions.Def_Foundations_OPRFAdaptive

/-! Correct-or-random games observe the malicious sender's final message and
private state together with the receiver's output key. The full encoded packet
is available only to the delivery algorithm and to the single-session test. -/
namespace Foundations.OPRFDialogue
open SigabaNeo Cslib AdaptiveOTSessions OTSessionLoop MerkleBounds

noncomputable def jointM (i : Instance) :=
  (boot i.B i.privateInput).andThenLin
    (repeats (roundM i.B i.party i.peer) (buffer i.B i.party i.peer) i.rounds)

noncomputable def jointView (i : Instance) (x : Word) :=
  (sessions (exchange i.party i.peer) i.rounds ⟨[],x,i.privateInput⟩).map word

theorem joint_run (i : Instance) (hi : bounded i) (x : Word) (hx : x.length≤ i.B) :
    (jointM i).run x=jointView i x := by
  let R := roundM i.B i.party i.peer
  have cap (x : Word) (_ : x.length≤buffer i.B i.party i.peer) (y) (hy : y∈(R.run x).support) :
      y.length≤buffer i.B i.party i.peer := (ElGamalR.length_le_time_of_mem_run R _ _ hy).trans (Nat.le_add_left ..)
  have init : fits i.B ⟨[],x,i.privateInput⟩ := ⟨by simp,hx,hi.2.2.1⟩
  rw [jointM,Machine.run_andThenLin,boot_run _ _ _ hx,PMF.pure_bind,
    run_repeats _ _ _ cap _ ((word_cap _ _ init).trans (Nat.le_add_right ..))]
  suffices ∀ t (z : State),fits i.B z → sessions R.run t (word z)=(sessions (exchange i.party i.peer) t z).map word by
    exact this i.rounds _ init
  intro t
  induction t with
  | zero => simp [sessions]
  | succ t ih =>
    intro z hz
    simp only [sessions,PMF.map_bind]
    rw [show R.run (word z)=_ from round_run _ _ _ hi.1 hi.2.1 z hz,PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    exact ih y (exchange_fits _ _ _ hi.1 hi.2.1 z hz y hy)

theorem joint_cost : Poly size (fun i => (jointM i).cost) := by
  have hb : Poly size Instance.B := linear fun i => by unfold size;omega
  have ht : Poly size Instance.rounds := linear fun i => by unfold size;omega
  have hk : Poly size (fun i => i.privateInput.length) := linear fun i => by unfold size;omega
  have hc : Poly size fun i => packetCap i.B := ((const 10).mul hb).add (const 6)
  have hswap := ((const GGMHM.KM).mul (((const 160).mul (hb.add (const 1))).pow 2)).of_le fun i => swap_cost i.B
  have halfP (a : Instance → Party) (ha : Poly size fun i => (a i).machine.cost) :
      Poly size fun i => (half i.B (a i)).cost :=
    composeP (((((const 4).mul hc).add (const 15921400)).mul ha).of_le (fun _ => Carry.cost_onFirst_le ..)) hswap
  have hr : Poly size fun i => (roundM i.B i.party i.peer).cost :=
    composeP (halfP Instance.party (linear fun i => by unfold size;omega))
      (halfP Instance.peer (linear fun i => by unfold size;omega))
  have hbuf := hc.add (hr.of_le fun i => MLoop.time_le_cost (roundM i.B i.party i.peer))
  exact composeP (((const GGMHM.KM).mul (((const 30).mul ((hb.add hk).add (const 1))).pow 2)).of_le
    (fun i => boot_cost i.B i.privateInput)) (repeat_poly hbuf ht hr)

noncomputable def processed (i : Instance) := (jointM i).andThenLin i.finish
noncomputable def suffix (i : Instance) (t : ℕ) := i.finish.andThenLin (tailTest (processed i) i.test i.B t)

theorem suffix_cost : ∃ K e : ℕ,∀ (i : Instance) (t : ℕ),t≤ i.sessions → (suffix i t).cost≤K*(size i+1)^e := by
  obtain ⟨k,d,h⟩ := tail_uniform
  have hf : Poly size fun i => i.finish.cost := linear fun i => by unfold size;omega
  have ha : Poly size fun i => i.test.cost := linear fun i => by unfold size;omega
  have hb : Poly size Instance.B := linear fun i => by unfold size;omega
  have ht : Poly size Instance.sessions := linear fun i => by unfold size;omega
  have hm : Poly size fun i => (processed i).cost := composeP joint_cost hf
  obtain ⟨K,e,hp⟩ := ((const 500000).mul hf).mul ((const k).mul (((((hm.add ha).add hb).add ht).add (const 1)).pow d))
  refine ⟨K,e,fun i t ht => (Machine.cost_andThenLin_le_mul ..).trans ((Nat.mul_le_mul_left _ ?_).trans (hp i))⟩
  exact (h _ _ _ _).trans (by gcongr)

theorem accepted_comp (M A : Machine) (μ : PMF Word) :
    (M.andThenLin A).acceptProb μ=A.acceptProb (μ.bind M.run) := by
  simp only [Machine.acceptProb,PMF.bind_bind]
  rw [show (M.andThenLin A).run=(fun a => (M.run a).bind A.run) from funext (Machine.run_andThenLin M A)]

end Foundations.OPRFDialogue
