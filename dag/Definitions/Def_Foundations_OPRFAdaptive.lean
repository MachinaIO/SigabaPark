import Definitions.Def_Foundations_OPRFExchangeCost

/-! Adaptive computational composition of a bounded multiround OPRF. A
one-session guarantee against machine tests suffices. The constant and degree
cover both the inner dialogue and the outer adaptive continuation. -/
namespace Foundations.OPRFDialogue
open SigabaNeo Cslib AdaptiveOTSessions MerkleBounds OTSessionLoop OTProtocolSessions

structure Instance where
  B : ℕ
  rounds : ℕ
  sessions : ℕ
  party : Party
  peer : Party
  privateInput : Word
  finish : Machine
  test : Machine

def size (i : Instance) := i.B+i.rounds+i.sessions+i.party.machine.cost+i.peer.machine.cost+
  i.privateInput.length+i.finish.cost+i.test.cost

noncomputable def impl (i : Instance) := protocol i.B i.rounds i.party i.peer i.privateInput i.finish
noncomputable def localReal (i : Instance) := real i.rounds i.party i.peer i.privateInput i.finish

def bounded (i : Instance) := i.party.machine.time≤ i.B ∧ i.peer.machine.time≤ i.B ∧
  i.privateInput.length≤ i.B ∧ i.finish.time≤ i.B

theorem transition (i : Instance) (hi : bounded i) (x : Word) (hx : x.length≤ i.B) :
    (impl i).run x=localReal i x := protocol_run _ _ _ _ _ _ hi.1 hi.2.1 hi.2.2.1 x hx

theorem real_length (i : Instance) (hi : bounded i) (x y : Word) (hy : y∈(localReal i x).support) : y.length≤ i.B := by
  obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff ..).mp hy
  exact (ElGamalR.length_le_time_of_mem_run i.finish _ _ ha).trans hi.2.2.2

theorem implementation_cost : Poly size (fun i => (impl i).cost) := by
  apply protocol_poly <;> apply linear <;> intro i <;> simp only [size] <;> omega

theorem adaptive_uniform : ∃ K e : ℕ,∀ (s : ℕ) (i : Instance) (ideal : Word → PMF Word),
    bounded i →
    (∀ x : Word,x.length≤ i.B → ∀ y∈(ideal x).support,y.length≤ i.B) →
    (∀ x : Word,x.length≤ i.B → ∀ D : Machine,
      IndistBits s D.cost (D.acceptProb (localReal i x)) (D.acceptProb (ideal x))) →
    ∀ x : Word,x.length≤ i.B →
    |i.test.acceptProb (AdaptiveOTSessions.sessions (localReal i) i.sessions x)-
      i.test.acceptProb (AdaptiveOTSessions.sessions ideal i.sessions x)|≤
      i.sessions*Real.sqrt ((K*(size i+1)^e : ℕ)/(2:ℝ)^s) := by
  obtain ⟨C,d,h⟩ := computational
  have ha : Poly size fun i => i.test.cost := linear fun i => by unfold size;omega
  have hb : Poly size Instance.B := linear fun i => by unfold size;omega
  have ht : Poly size Instance.sessions := linear fun i => by unfold size;omega
  obtain ⟨K,e,hu⟩ := (const C).mul (((((implementation_cost.add ha).add hb).add ht).add (const 1)).pow d)
  refine ⟨K,e,?_⟩
  intro s i ideal hi hid hs x hx
  have realCap (a : Word) (ha : a.length≤ i.B) (w) (hw : w∈((impl i).run a).support) : w.length≤ i.B := by
    rw [transition i hi a ha] at hw
    exact real_length i hi a w hw
  have eq (t : ℕ) (a : Word) (ha : a.length≤ i.B) : sessions (impl i).run t a = sessions (localReal i) t a := by
    induction t generalizing a with
    | zero => rfl
    | succ t ih =>
      simp only [sessions,transition i hi a ha]
      apply Probability.PMF.bind_congr_on_support
      intro w hw;exact ih w (real_length i hi a w hw)
  have hh := h s (impl i) i.test i.B i.sessions ideal realCap hid
    (fun a ha => by rw [transition i hi a ha]; exact hs a ha) x hx
  rw [eq _ x hx] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hu i

theorem receiver_uniform : ∃ K e : ℕ,∀ (s : ℕ) (i : Instance) {n : ℕ} (sim : ReceiverSimulator n)
    (get : Fin n → Word), bounded i → sim.next.time≤ i.B →
    (∀ x : Word,x.length≤ i.B → ∀ D : Machine, IndistBits s D.cost
      (D.acceptProb (localReal i x)) (D.acceptProb ((idealStep sim get x).map Prod.fst))) →
    ∀ x : Word,x.length≤ i.B →
    |i.test.acceptProb (sessions (localReal i) i.sessions x)-
      i.test.acceptProb ((logged sim get i.sessions x).map Prod.fst)| ≤
      i.sessions*Real.sqrt ((K*(size i+1)^e : ℕ)/(2:ℝ)^s) ∧
    ∀ z∈(logged sim get i.sessions x).support,z.2.length≤ i.sessions := by
  obtain ⟨K,e,h⟩ := adaptive_uniform
  refine ⟨K,e,?_⟩
  intro s i n sim get hi hb hs x hx
  rw [erase_log]
  refine ⟨h s i _ hi ?_ hs x hx,log_length sim get _ x⟩
  intro a _ y hy
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  obtain ⟨coins,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact (ElGamalR.length_le_time_of_mem_run sim.next _ _ hw).trans hb

end Foundations.OPRFDialogue
