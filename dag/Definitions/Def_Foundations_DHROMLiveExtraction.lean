import Definitions.Def_Foundations_DHROMInteractiveReader

/-! # Reading a live interactive DH adversary's ROM log at termination
A finite-control clock regains control even on adversary timeout. The
original input is the two public DH encodings. The postprocessor receives
the actual complete public log, while the decision oracle remains live. -/
namespace Foundations.DHROMLiveExtraction
open SigabaNeo Cslib ROM ROMKDF CacheEncoding DLog DHSigncryptionROM
variable {k : ℕ}
noncomputable def finish (P : Machine) (A : Machine (k+1)) :=
  OutQ.outQuery (ThresholdOracleClock.machine A) P.time
noncomputable def machine (h : ROM.Params) (P : Machine) (A : Machine (k+1)) :=
  DHROMInteractiveReader.native h P (finish P A)

theorem run {U : Type} (h : ROM.Params) (P : Machine) (A : Machine (k+1))
    (O : Fin k × Word → StateT U PMF Word) (input : Word) (u : U)
    (small : ∀ q v r,r∈(O q v).support → r.1.length≤1) :
    (machine h P A).runWith O input u =
      (A.runWith (DHROMDecisionHash.host (ROM.hash h true) O) input (empty,u)).bind
        fun z => (P.run (log z.2.1)).map fun w => (w,z.2.2) := by
  let J := DHROMInteractiveReader.host h P O
  have lower : (fun q : Fin (k+1) × Word => J (q.1.castSucc,q.2)) =
      DHROMDecisionHash.host (ROM.hash h true) O := by
    funext q s
    simp [J,DHROMInteractiveReader.host,ChapterThirteenPrivateStore.host,DHROMInteractiveReader.route,
      DHROMInteractiveReader.steps,DHROMDecisionHash.host]
    cases DHROMDecisionHash.route q.1 <;> rfl
  have last (w : Word) (s : State × U) : J (Fin.last (k+1),w) s =
      (P.run (log s.1)).map fun y => (y,s) := by
    simp [J,DHROMInteractiveReader.host,ChapterThirteenPrivateStore.host,DHROMInteractiveReader.route,
      DHROMInteractiveReader.steps,DHROMInteractiveReader.read,PMF.map_comp,Function.comp_def]
  have cap (w : Word) (s : State × U) (r : Word × State × U) (hr : r∈(J (Fin.last (k+1),w) s).support) :
      r.1.length≤P.time := by
    rw [last] at hr
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact ElGamalM.length_le_time_of_mem _ _ _ hy
  rw [machine,DHROMInteractiveReader.exactRun _ _ _ _ _ _ small]
  change ((finish P A).runWith J input (empty,u)).map _=_
  rw [finish,OutQ.runWith_outQuery _ _ J _ _ (by rw [lower];exact ThresholdOracleClock.halts A _ input (empty,u)) cap,
    lower,ThresholdOracleClock.law,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext z
  rw [last,PMF.map_comp];rfl

noncomputable def experiment (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ)
    (P : Machine) (A : Machine (k+1)) :=
  G.expLaw.bind fun a => G.expLaw.bind fun b =>
    (A.runWith (DHROMDecisionHash.host (ROM.hash h true) (DHROMDecisionAdversary.decision G (e a b)))
      (encodeTuple [G.elt a,G.elt b]) (empty,())).bind
      fun z => (P.run (log z.2.1)).map fun w => (w,shared G a b)

theorem game (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ) (P : Machine) (A : Machine (k+1)) :
    challenge G e (machine h P A)=experiment h G e P A := by
  unfold challenge experiment
  apply congrArg (PMF.bind _)
  funext a
  apply congrArg (PMF.bind _)
  funext b
  rw [show (fun (q : Fin k × Word) (s : Unit) => PMF.pure (test G (e a b q.1) q.2,s))=
    DHROMDecisionAdversary.decision G (e a b) from rfl,run h P A]
  · change (_ >>= _) = _
    simp only [Probability.PMF.monad_bind_eq_bind,PMF.bind_bind,PMF.bind_map,←PMF.bind_pure_comp,Function.comp_apply,PMF.pure_bind]
    rfl
  intro q u r hr
  rw [DHROMDecisionAdversary.decision,PMF.mem_support_pure_iff] at hr
  subst r
  unfold test
  split <;> simp [encBit]
end Foundations.DHROMLiveExtraction
