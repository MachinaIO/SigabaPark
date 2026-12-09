import Definitions.Def_Foundations_BonehFranklinTicketExperiment

/-! The uniformly sampled key is fixed in a deterministic constant KDF.
Moving its draw ahead of the adversary gives a native, unstopped
cipher-only privacy experiment with the original ROM and game state. -/
namespace Foundations.BonehFranklin.UniformEndpoint
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open scoped ENNReal
noncomputable def constKey (key : Word) : Impl KDF.sig where
  machine _ := GlueP.wordMP (encodeTuple [key])
  deterministic _ _ := GlueP.deterministic_boundedM _ (SigabaNeo.Tape.Prog.coinFree_putW ..) _

noncomputable def fixed (C : Components) (key : Word) : Components := {C with kdf:=constKey key}

theorem eval (q : KDF.Params) (key x y : Word) :
    KDF.eval q (constKey key) x y=PMF.pure key := by
  unfold KDF.eval out1 Impl.run
  rw [show (constKey key).machine .eval=GlueP.wordMP (encodeTuple [key]) from rfl,GlueP.run_wordMP]
  simp [KDF.sig,show decodeTuple 1 (encodeTuple [key])=[key] from decodeTuple_encodeTuple [key]]

noncomputable def native (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (k : ℕ) :=
  (uniformWord k).bind fun key => privacyExp P.val p (fixed C key) b A

set_option maxHeartbeats 900000 in
theorem fixed_game (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (key : Word) :
    RealGuess.real P p (fixed C key) b A =
    (Probability.PMF.uniformOfFintype (Fin (A.time+1))).bind fun i =>
      (BLSGroupROM.uniformScalar P).bind fun a => (BLSGroupROM.uniformScalar P).bind fun β =>
        (BLSGroupROM.uniformScalar P).bind fun ρ => TicketExperiment.keyed P p C b A i.val a β (P.val.g2 ρ.val) key := by
  unfold RealGuess.real
  apply RSATDF.MachAssembly.bind_congr_support;intro i _
  apply RSATDF.MachAssembly.bind_congr_support;intro a _
  apply RSATDF.MachAssembly.bind_congr_support;intro β _
  apply RSATDF.MachAssembly.bind_congr_support;intro ρ _
  let z : Fin P.val.q := ⟨a.val*β.val*ρ.val%P.val.q,Nat.mod_lt _ (Pairing.Params.primes_of_check P.property.1).2.pos⟩
  apply (TicketExperiment.key_at_setup P p (fixed C key) b A i.val a β ρ z).trans
  change ((KDF.eval C.kdfParams (constKey key) _ _).bind _) = _
  rw [eval,PMF.pure_bind]
  unfold TicketExperiment.keyed
  rfl

theorem uniform_game (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (H k : ℕ) :
    TicketExperiment.keyGame P p C b A H k true =
      (uniformWord k).bind fun key => RealGuess.real P p (fixed C key) b A := by
  have read (i a β hdr key) : TicketExperiment.readKey P p C b A i a β (encodeTuple [hdr,key]) =
      TicketExperiment.keyed P p C b A i a β hdr key := by
    unfold TicketExperiment.readKey
    rw [show decodeArgs 2 (encodeTuple [hdr,key])=some [hdr,key] from CPACipher.decodeArgs_encodeTuple [hdr,key]]
  unfold TicketExperiment.keyGame KDFHybrid.headerKey
  simp only [ite_true,PMF.bind_bind,PMF.bind_map,Function.comp_def,read,fixed_game,
    PMF.bind_const,KDFHybrid.X]
  conv_rhs => rw [PMF.bind_comm (uniformWord k)]
  congr 1;funext i
  conv_rhs => rw [PMF.bind_comm (uniformWord k)]
  congr 1;funext a
  conv_rhs => rw [PMF.bind_comm (uniformWord k)]
  congr 1;funext β
  exact (PMF.bind_comm ..).symm

theorem event (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (H k : ℕ)
    (E : StoppedEvent.Summary → Prop) (legal : ∀ t, E t → ∃ i, StoppedEvent.selected b t=some i) :
    prob (TicketExperiment.keyGame P p C b A H k true) (fun z => z.2.stopped=false ∧ E (StoppedEvent.view z)) =
      prob (native P p C b A k) (fun t => E (StoppedEvent.nativeView t)) / (A.time+1 : ℕ) := by
  let U := uniformWord k
  let n := A.time+1
  let S := fun key => RealGuess.real P p (fixed C key) b A
  let D := fun key => privacyExp P.val p (fixed C key) b A
  let X : Set (Word × IndexedSimulator.State P) := {z | z.2.stopped=false ∧ E (StoppedEvent.view (P:=P) z)}
  let Y : Set Guessing.Trace := {t | E (StoppedEvent.nativeView t)}
  have he (key : Word) : (S key).toOuterMeasure X = (D key).toOuterMeasure Y * (n : ℝ≥0∞)⁻¹ := by
    apply (ENNReal.toReal_eq_toReal_iff' (Probability.PMF.toOuterMeasure_ne_top _ _) (ENNReal.mul_ne_top (Probability.PMF.toOuterMeasure_ne_top _ _) (by simp [n]))).mp
    simpa only [S,D,X,Y,n,prob,div_eq_mul_inv,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast] using
      BonehBoyen.CertifiedVerifier.privacy P p (fixed C key) b A E legal
  rw [uniform_game]
  change ((U.bind S).toOuterMeasure X).toReal=((U.bind D).toOuterMeasure Y).toReal/(n:ℝ)
  simp only [PMF.toOuterMeasure_bind_apply,he,←mul_assoc,ENNReal.tsum_mul_right,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv]
end Foundations.BonehFranklin.UniformEndpoint
