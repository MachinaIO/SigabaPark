import Definitions.Def_Foundations_ThresholdCCABudget
import Definitions.Def_Foundations_ThresholdCCAHosted

/-! # Uniform two-channel simulation of threshold associated-data-only CCA -/
namespace Foundations.ThresholdCCABudget
open SigabaNeo Cslib Turing MRoutine EtMR CSM MerkleBounds GenericThresholdDecC ThresholdCCAParameters
open ThresholdCCAPorts (Data)
open ThresholdCCAControlCost (Sized)

set_option maxHeartbeats 2000000 in
theorem ports (o : Fin 5) : Sized (z:=z) (fun i => i.data.ports o) := by
  let h := bounds
  have width := ((const (nn (NonceRouteWorkspace.carrier 0))).add
    ((const 4096).mul ((h.T.add ((const 20).mul h.B)).add (const 30)))).of_le
    (f:=fun i => nn i.data.C) (fun i => by rw [Data.C,NonceRouteWorkspace.width_eq])
  have ex := ThresholdCCAControlCost.exchange (z:=z) Instance.data
  obtain ⟨M,N,U,V⟩ := machines
  fin_cases o
  · have t := h.n.of_le (f:=fun i => i.p.t-1) (by intro i;have := i.p.t_le;omega)
    have per := (((const 10).mul h.n).add ((const 2).mul h.B)).add (const 48)
    have sc := (((h.n.mul per).add ((const 60).mul ((h.B.add t).add (const 1)))).add (const 50)).of_le
      (f:=fun i => i.data.setupP.pcount) (by
        intro i
        apply ThresholdSetupPort.count
        intro v hv;apply (i.data.setup_keys i.fits v hv).trans
        have h := i.fits.enough;unfold Data.allocation at h;omega)
    exact ThresholdCCAControlCost.localPort _ h.T h.B sc (fun _ => (ThresholdSetupPort.shape ..).1)
  · exact ThresholdCCAControlCost.guarded _ true _ h.T h.B h.K (ex true h.T width M N U V)
  · exact ThresholdCCAControlCost.opening _ _ _ h.T h.B h.K h.n h.canonical (ex false h.T width M N U V)
  · exact ThresholdCCAControlCost.localPort (fun _ => ThresholdDecisionPort.program) h.T h.B
      (const ThresholdDecisionPort.program.pcount) (fun _ => by simp [ThresholdDecisionPort.program,SigabaNeo.Tape.Prog.LoopFree,SigabaNeo.Tape.Prog.nop])
  · have c := (((((const 50).mul (h.T.add (const 1))).add h.pre).add h.post).add (const 30)).of_le
      (f:=fun i => i.data.initP.pcount) (fun _ => (ThresholdCCASessionInit.bounds ..).2.2)
    exact ThresholdCCAControlCost.localPort _ h.T h.B c (fun _ => (ThresholdCCASessionInit.bounds ..).1)

private theorem sum_poly {n : ℕ} (f : Instance → Fin n → ℕ) (h : ∀ o,P (fun i => f i o)) :
    P (fun i => ∑ o,f i o) := by
  induction n with
  | zero => simpa using (const (z:=z) 0)
  | succ n ih =>
    simpa only [Fin.sum_univ_succ] using (h 0).add (ih (fun i o => f i o.succ) (fun o => h o.succ))

private theorem workspace (i : Instance) : let D := i.data
    3^(42+mTapes D.Mc) ≤ 3^45*((D.M.cost+D.N.cost+D.U.cost+D.V.cost)^2) := by
  intro D
  let k := max (max D.M.tapes D.N.tapes) (max D.U.tapes D.V.tapes)
  have join (a b c d : ℕ) (ha : 3^a≤c) (hb : 3^b≤d) : 3^(max a b)≤c+d := by
    rcases le_total a b with h|h
    · rw [Nat.max_eq_right h];omega
    · rw [Nat.max_eq_left h];omega
  have u := join _ _ _ _ (ElGamalE.three_pow_tapes_le D.M) (ElGamalE.three_pow_tapes_le D.N)
  have v := join _ _ _ _ (ElGamalE.three_pow_tapes_le D.U) (ElGamalE.three_pow_tapes_le D.V)
  have hp : 3^k≤D.M.cost+D.N.cost+D.U.cost+D.V.cost := by have e := join _ _ _ _ u v;unfold k;omega
  change 3^(42+(k+k+1+2))≤_
  rw [show 42+(k+k+1+2)=45+k*2 by omega,pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)

theorem uniform_cost : P (fun i => (i.data.machine i.A i.hostCap).cost) := by
  let h := bounds
  have clocks := sum_poly _ (fun o => (ports o).time)
  have states := (const 1).add (sum_poly _ (fun o => (const 9).add ((ports o).states.add (const 1))))
  obtain ⟨M,N,U,V⟩ := machines
  have exp := ((const (3^45)).mul ((((M.add N).add U).add V).pow 2)).of_le workspace
  have dim := exp.of_le (f:=fun i => 42+mTapes i.data.Mc) (by intro i;exact (Nat.lt_pow_self (by decide : 1<3)).le)
  have reply := ((((const 6).mul h.B).add (const 3)).add (h.n.mul (((const 2).mul h.B).add (const 1)))).add (const 1)
  have total := ((((((((h.a.add h.pw).add h.V).add (const 1)).add clocks).add reply).add states).add exp).add dim).add (const 39)
  exact ((const (400*360*3^12*10000+1000000)).mul (total.pow 10)).of_le
    (fun i => ThresholdForwardMachine.cost i.data.ports i.A _ _ _ _ _ (by decide) (by decide))

theorem uniform : ∃ K d : ℕ, ∀ (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) (k : ℕ) (hcor : PKE.Correct b E)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (domain : ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
      ∀ w ∈ (SecretSharing.share (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp p) S m).support,
        ∀ i : Fin p.n, PKE.IsMsg b (encodeTuple [d,Threshold.share p.n w (i+1)])),
    ∀ (A : Machine 3) (bit : Bool) (r : ℕ), r < p.n → ∃ R : Machine 2,
      Hybrid.Simulates p b S E k A bit r R ∧ R.cost ≤ K*(Hybrid.simulationSize p b S E k + A.cost)^d := by
  obtain ⟨K,d,budget⟩ := uniform_cost
  refine ⟨K*2^d,d,?_⟩
  intro p b S E k correct width legal A outer r hr
  let j : Fin p.n := ⟨r,hr⟩
  obtain ⟨l,t,order⟩ := List.mem_iff_append.mp (List.mem_finRange j)
  have len := congrArg List.length order
  simp only [List.length_finRange,List.length_append,List.length_cons] at len
  have lt : l.length<p.n := by omega
  have eqn := congrArg (fun v : List (Fin p.n) => v[l.length]?) order
  simp [List.getElem?_eq_getElem (by simpa using lt : l.length<(List.finRange p.n).length),List.getElem?_append] at eqn
  have index : l.length=j.val := congrArg Fin.val eqn
  apply ThresholdAuxiliaryKeys.decryption_machine p b S E k j outer A width legal correct
  intro x hx
  let i : Instance := ⟨p,b,S,E,k,A,j,outer,x,hx,l,t,order,index⟩
  refine ⟨i.data.machine A i.hostCap,?_,i.supported_run width legal correct⟩
  have pos : 1≤z i := by unfold z Hybrid.simulationSize;omega
  apply (budget i).trans
  calc
    K*(z i+1)^d ≤ K*(2*z i)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc];rfl

end Foundations.ThresholdCCABudget
