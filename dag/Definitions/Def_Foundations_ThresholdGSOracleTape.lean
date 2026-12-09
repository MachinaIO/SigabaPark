import Definitions.Def_Foundations_ThresholdGSOraclePorts

set_option maxHeartbeats 1000000
namespace Foundations.ThresholdGSOracleTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ElGamalM GGMHM GlueP RSAHashWires RSAHashStages ShamirRoot
open ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing ThresholdGSFlatRelay
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

variable {τ : Type}

private theorem agree_calls {σ : Type} (A : Machine 2) (x : List Bool)
    (O O' : Fin 2 × List Bool → StateT σ PMF (List Bool))
    (h : ∀ q, q.2.length ≤ A.time → O q = O' q) (s : σ) : A.runWith O x s = A.runWith O' x s := by
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time x).2
  unfold Machine.runWith ProbOracleComp.runWith OracleComp.runWith
  apply congrFun
  generalize hpr : A.machine.runOracle A.time x = pr at *
  clear hpr
  let O₁ := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) O
  let O₂ := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) O'
  change OracleComp.interpret O₁ pr = OracleComp.interpret O₂ pr
  induction pr with
  | pure a => rfl
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hb
    change OracleComp.interpret O₁ (OracleComp.query q >>= cont) =
      OracleComp.interpret O₂ (OracleComp.query q >>= cont)
    rw [OracleComp.interpret_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_query]
    have he : O₁ q = O₂ q := by cases q with
                               | inl _ => rfl
                               | inr q => exact h q hq
    rw [he]
    exact congrArg _ (funext fun i => ih i (hcont i))

private theorem relay_law (E : W → StateT τ PMF W) (D : W → StateT τ PMF (H × Option H))
    (packet render : H → Option H → W) (R : Processors) (A : Machine 2) (lim : ℕ)
    (boundedPass : ∀ c t a,c.length≤A.time → a∈(E c t).support →
      (R 0).run (encodeTuple [a.1.take lim,c])=PMF.pure a.1)
    (shares : ∀ v u (c : W),c.length≤A.time →
      (R 1).run (encodeTuple [(packet v u).take lim,c])=PMF.pure (render v u))
    (x : W) (s : τ) :
    (machine R A lim).runWith (host H E D packet) x s=A.runWith (host H E D render) x s := by
  rw [ThresholdGSFlatRelay.run]
  apply agree_calls
  rintro ⟨o,c⟩ hc
  funext t
  fin_cases o
  · change ((E c t).bind fun r => ((R 0).run (encodeTuple [r.1.take lim,c])).map (fun v => (v,r.2)))=E c t
    conv_rhs => rw [←PMF.bind_pure (E c t)]
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    rw [boundedPass c t r hc hr,PMF.pure_map]
  · change ((PMF.map _ (D c t)).bind _)=(D c t).map _
    rw [PMF.bind_map]
    conv_rhs => rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    rintro ⟨⟨v,u⟩,st⟩ _
    change ((R 1).run (encodeTuple [(packet v u).take lim,c])).map (fun z => (z,st))=_
    rw [shares v u c hc,PMF.pure_map]
    rfl

theorem execution (w b h : ℕ) (ys : L → ZMod q) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ v : H,v^q=1) (E : W → StateT τ PMF W) (D : W → StateT τ PMF (H × Option H))
    (bound : ∀ u s r,r∈(E u s).support → r.1.length≤h) (A : Machine 2) (x : W) (s : τ) :
    (reduction (P:=P) p L num w b h ys A).runWith (host H E D (reply H w)) x s =
      A.runWith (host H E D (fun v u => ThresholdGSVectorGame.serialize H w (fun i => u.map fun z =>
        publicShares p L v z ys i))) x s := by
  let lim := max h (length w)
  let Z := A.time+lim
  unfold reduction
  apply relay_law
  · intro c t a hc ha
    have sz := (bound c t a ha).trans (show h≤lim from le_max_left ..)
    rw [List.take_of_length_le sz]
    exact extract_run Z _ _ (by dsimp [Z];omega) (by dsimp [Z];omega)
  · intro v u c hc
    have wl : length w≤lim := le_max_right ..
    rw [List.take_of_length_le ((reply_len ..).le.trans wl)]
    exact post_run H p L num w b Z ys hw hn hb order v u c (by dsimp [Z];omega) (by dsimp [Z];omega)

end Foundations.ThresholdGSOracleTape
