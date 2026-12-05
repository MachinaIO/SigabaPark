import Definitions.Def_Foundations_CommittedTerminalCost

/-! # Wiring the one-DDH native test from group arithmetic and adversary stages -/
namespace Foundations.CommittedCompiledTest
open SigabaNeo Cslib Probability.PMF LinearSigma.Generic CommittedCircuit CommittedCircuitVector
open ConversationNativeBound Turing.MultiTapeTM
variable {q n m : ℕ} [Fact q.Prime] {G V C S : Type} [Fintype G] [AddCommGroup G]
  [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
variable (g : G) (ι : C ↪ ZMod q) (μ : PMF (First q n m V C S))
  (D : S → Transcript q n m G V → PMF Bool)

noncomputable def actual (t : ℕ) (v : G) (xs : List (G×G)) :=
  μ.bind fun a => ComputationalViews.fromList m (fun pairs =>
    (LinearSigma.draws q t (CommittedTerminal.count n m)).bind fun r =>
      D a.state (CommittedTerminal.transcript g ι a v pairs r)) xs

theorem close (t : ℕ) (v : G) (xs : List (G×G)) :
    dist (actual g ι μ D t v xs) (CommittedNativeReduction.finish g ι μ D v xs) ≤
    CommittedTerminal.count n m*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by
  classical
  by_cases h : xs.length=m
  · simpa [actual,CommittedNativeReduction.finish,ComputationalViews.fromList,h] using
      CommittedTerminal.close g ι t μ D v (fun i => xs.get ⟨i.val,by omega⟩)
  · simp [actual,CommittedNativeReduction.finish,ComputationalViews.fromList,h]
    positivity

noncomputable def padrun (r t cap : ℕ) (E : Machine) := SigmaVectorContinuation.machine r t cap E
theorem pad_law {k : ℕ} (f : (Fin k → ZMod q) → G × G) (enc : G × G → Word)
    (t cap : ℕ) (E : Machine) (base : Word) (fits : (frame []++base).length ≤ cap)
    (arith : ∀ w : Word,w.length=t*k → E.run (frame w++base)=PMF.pure (enc (f (LinearSigma.unpack q t k w)))) :
    (padrun k t cap E).run (frame []++base) = ((LinearSigma.draws q t k).map f).map enc := by
  rw [padrun,SigmaVectorContinuation.machine,Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ fits,bits_run,
    PMF.bind_map,←LinearSigma.unpack_uniform,PMF.map_comp,PMF.map_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  exact arith w (BitString.length_of_mem_support_uniformList hw)

theorem pad_dist {k : ℕ} (f : (Fin k → ZMod q) → G × G) (t : ℕ) :
    dist ((LinearSigma.draws q t k).map f) ((uniformOfFintype _).map f) ≤ k*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by
  rw [SigmaVectorContinuation.draws_iid,←iid_uniformOfFintype]
  exact (dist_map_le ..).trans ((dist_iid_le ..).trans (mul_le_mul_of_nonneg_left
    (by simpa [LinearSigma.draw] using dist_map_natCast_uniformOfFintype_le (2^t) q) (Nat.cast_nonneg _)))

def packet (base : G → Word) (pair : G×G → Word) (v : G) (p : G×G) (a b : List (G×G)) :=
  encodeTuple ([frame []++base v,pair p]++a.map pair++b.map pair)

def vector (p : G×G) (a b : List (G×G)) (h : (a++p::b).length=m) (i : Fin m) :=
  (a++p::b).get ⟨i.val,by omega⟩

structure Ports (t : ℕ) where
  base : G → Word
  pair : G×G → Word
  firstWord : First q n m V C S → Word
  terminalInput : S → Transcript q n m G V → Word
  read : Word → Bool
  cap : ℕ
  width : ℕ
  realArithmetic : Machine
  dummyArithmetic : Machine
  first : Machine
  arithmetic : Fin m → Machine
  terminal : Machine
  base_fits : ∀ v,(frame []++base v).length ≤ cap
  key_width : ∀ v,(frame []++base v).length ≤ width
  pair_width : ∀ p,(pair p).length ≤ width
  real_law : ∀ v w,w.length=t*1 → realArithmetic.run (frame w++base v) =
    PMF.pure (pair (CommittedPadMachines.real g v (LinearSigma.unpack q t 1 w)))
  dummy_law : ∀ v w,w.length=t*2 → dummyArithmetic.run (frame w++base v) =
    PMF.pure (pair (CommittedPadMachines.dummy g (LinearSigma.unpack q t 2 w)))
  first_law : first.run []=μ.map firstWord
  input_bound : ∀ (i : Fin m) v p (a b : List (G×G)), a.length=i.val → b.length=m-(i.val+1) →
    ∀ s∈μ.support,(frame (firstWord s)++packet base pair v p a b).length ≤ cap
  arithmetic_law : ∀ (i : Fin m) v p (a b : List (G×G)) (ha : a.length=i.val) (hb : b.length=m-(i.val+1)),
    ∀ s∈μ.support,∀ w : Word,w.length=t*CommittedTerminal.count n m →
    let len : (a++p::b).length=m := by simp [ha,hb];have := i.isLt;omega
    (arithmetic i).run (frame w++(frame (firstWord s)++packet base pair v p a b)) =
      PMF.pure (terminalInput s.state (CommittedTerminal.transcript g ι s v (vector p a b len)
        (LinearSigma.unpack q t (CommittedTerminal.count n m) w)))
  terminal_law : ∀ s z,(terminal.run (terminalInput s z)).map read=D s z

variable {g ι μ D} {t : ℕ} (P : Ports g ι μ D t)
noncomputable def components : Components m (actual g ι μ D t) where
  key v := frame []++P.base v
  view := P.pair
  verdict := P.read
  R := padrun 1 t P.cap P.realArithmetic
  S := padrun 2 t P.cap P.dummyArithmetic
  D i := CommittedTerminal.machine P.cap t n m P.first (P.arithmetic i) P.terminal
  real v := (LinearSigma.draws q t 1).map (CommittedPadMachines.real g v)
  sim _ := (LinearSigma.draws q t 2).map (CommittedPadMachines.dummy g)
  width := P.width+(padrun 1 t P.cap P.realArithmetic).time+(padrun 2 t P.cap P.dummyArithmetic).time
  rwid := by omega
  swid := by omega
  kwid v := by have := P.key_width v;omega
  vwid p := by have := P.pair_width p;omega
  real_law v := pad_law _ _ _ _ _ _ (P.base_fits v) (P.real_law v)
  sim_law v := pad_law _ _ _ _ _ _ (P.base_fits v) (P.dummy_law v)
  test_law i v p a b ha hb := by
    have len : (a++p::b).length=m := by simp [ha,hb];have := i.isLt;omega
    obtain ⟨s,hs⟩ := μ.support_nonempty
    have input := P.input_bound i v p a b ha hb s hs
    simp only [List.length_append] at input
    have run := CommittedTerminal.run g ι P.cap t P.first (P.arithmetic i) P.terminal μ D P.firstWord
      P.terminalInput P.read (packet P.base P.pair v p a b) v (vector p a b len) (by omega)
      P.first_law (P.input_bound i v p a b ha hb) (P.arithmetic_law i v p a b ha hb) P.terminal_law
    unfold actual
    simp only [ComputationalViews.fromList,dif_pos len]
    exact run

theorem security (hg : Function.Bijective (fun s : ZMod q => s • g)) (δ : ℝ)
    (h : ∀ i,|(game (components P) (CommittedNativeReduction.bases (q:=q) g) (realPair (q:=q) g) i true).toReal -
      (game (components P) (CommittedNativeReduction.bases (q:=q) g) (fun _ => randomPair) i true).toReal| ≤ δ) :
    |(adaptive g ι μ D false true).toReal-(adaptive g ι μ D true true).toReal| ≤
      m*(δ+2*((2*(m-1)+CommittedTerminal.count n m:ℕ)*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t))) := by
  apply CommittedNativeReduction.native_bound g ι μ D hg _ (components P) t _ δ _ _ (close g ι μ D t) h
  · intro v
    change dist ((LinearSigma.draws q t 1).map (CommittedPadMachines.real g v)) _ ≤ _
    simpa only [CommittedPadMachines.real_uniform,Nat.cast_one,one_mul] using
      pad_dist (CommittedPadMachines.real (q:=q) g v) t
  · intro v
    change dist ((LinearSigma.draws q t 2).map (CommittedPadMachines.dummy g)) _ ≤ _
    simpa only [CommittedPadMachines.dummy_uniform g hg,Nat.cast_ofNat] using
      pad_dist (CommittedPadMachines.dummy (q:=q) g) t
end Foundations.CommittedCompiledTest
