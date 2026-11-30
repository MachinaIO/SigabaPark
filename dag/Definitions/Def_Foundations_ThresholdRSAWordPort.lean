import Definitions.Def_Foundations_ThresholdRSAAuxPort
import Definitions.Def_Foundations_ThresholdRSAForward
import Definitions.Def_Foundations_ThresholdAdaptivePrecision

/-! Exercise 22.9(c), two adaptive word channels. A query to the local
one-bit encryption service is decoded by its first bit (blank gives false).
The corrupted server's signed key pair is written literally at fixed width.
The ordinary left/right service is an independently stateful host. -/
namespace Foundations.ThresholdRSAWordPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Probability Turing
open ThresholdRSAAuxPort RSAHashStages RSAHashWires
open scoped ENNReal
abbrev Word := List Bool
variable {n : ℕ} [NeZero n]

def keyFields (e : ℕ) (k : ℤ × ℤ) := [[decide (k.1<0)],toBits e k.1.natAbs,[decide (k.2<0)],toBits e k.2.natAbs]
def sendBits (e : ℕ) (k : ℤ × ℤ) : List Wire :=
  (encodeTuple (keyFields e k)).map Sum.inl ++ [.inl true,.inr 0,.inl false]
def headP : Prog 2 := .ifBit 0 (.prim (.snoc 1 true)) (.prim (.snoc 1 false))
noncomputable def headM := (XProg.prog headP).toMachineB 0 1 1
theorem headLaw (q : Word) : headM.run q=PMF.pure [hd q] := by
  rw [headM,XProg.run_toMachineB (.prog headP) (by exact ⟨trivial,trivial⟩),
    XProg.law_eq_run_flat_cf _ (by rfl),PMF.pure_map]
  cases q with
  | nil => rfl
  | cons a s => cases a <;> rfl

noncomputable def service (rp : RSA.Params) (n b e : ℕ) [NeZero n] (i : Fin 3) (k : ℤ × ℤ) :=
  headM.andThenLin ((RSAHashWires.machine 1 (sendBits e k)).andThenLin (ThresholdRSAAuxPort.machine rp n b e i).M)

theorem service_law (rp : RSA.Params) (b e : ℕ) (i : Fin 3) (k : ℤ × ℤ)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : k.1.natAbs<2^e ∧ k.2.natAbs<2^e) (q : Word) :
    (service rp n b e i k).run q=(LinearSigma.draws n b 1).map (fun v => answer rp i k (hd q) (v 0)) := by
  have hr := RSAHashWires.run_machine 1 (sendBits e k) [hd q] (by simp)
  have wireLaw : List.map (read [hd q]) (sendBits e k)=encodeTuple (setupWords e k (hd q)) := by
    simp [sendBits,keyFields,setupWords,RSAHashWires.read,List.map_map,Function.comp_def,encodeTuple_cons,encodeTuple_nil,
      MultiTapeTM.frame,hd]
  rw [service,Machine.run_andThenLin,headLaw,PMF.pure_bind,Machine.run_andThenLin,hr,wireLaw,PMF.pure_bind]
  exact sample rp b e i k (hd q) hw hn he hk

noncomputable def oracle {σ : Type} (O : Fin 1 × Word → StateT σ PMF Word) (rp : RSA.Params)
    (i : Fin 3) (k : ℤ × ℤ) (μ : PMF (Fin 1 → ZMod n)) (q : Fin 2 × Word) (s : σ) :=
  if q.1=0 then O (0,q.2) s else μ.map (fun v => (answer rp i k (hd q.2) (v 0),s))

noncomputable def attacker (A : Machine 2) (R : ℕ) (rp : RSA.Params) (n b e : ℕ) [NeZero n] (i : Fin 3) (k : ℤ × ℤ) :=
  ThresholdRSAForward.reduction A A.time R (service rp n b e i k)

theorem adaptive {σ : Type} (A : Machine 2) (R : ℕ) (rp : RSA.Params) (b e : ℕ) (i : Fin 3) (k : ℤ × ℤ)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : k.1.natAbs<2^e ∧ k.2.natAbs<2^e)
    (O : Fin 1 × Word → StateT σ PMF Word) (hR : ∀ w s,∀ z∈(O (0,w) s).support,z.1.length≤R) (pk : Word) (s : σ) :
    CloseTo ((attacker A R rp n b e i k).runWith O pk s)
      (A.runWith (oracle O rp i k (Cslib.Probability.PMF.uniformOfFintype (Fin 1 → ZMod n))) pk s)
      (A.time*((n:ℝ≥0∞)/2^b)) := by
  rw [attacker,ThresholdRSAForward.run _ _ _ _ le_rfl _ hR]
  apply ThresholdAdaptivePrecision.run
  intro q t
  by_cases h : q.1=0
  · simp only [NonceTerminalMachine.host,oracle,h,ite_true]
    exact (CloseTo.refl _).mono zero_le
  · simp only [NonceTerminalMachine.host,oracle,h,ite_false,service_law rp b e i k hw hn he hk,PMF.map_comp]
    simpa [Function.comp_def] using (ThresholdRSAIntervalTape.residues_close (m:=n) b 1).map
      (fun v => (answer rp i k (hd q.2) (v 0),t))

end Foundations.ThresholdRSAWordPort
