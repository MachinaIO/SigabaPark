import Definitions.Def_Foundations_ThresholdGSROMProofClient

/-! # Threshold GS proof replacement for a simulator using the public oracle
The distinguisher requests genuine witness-bearing proofs in the real world.
In the public-oracle simulation its requests receive witness-independent proofs.
The transfer uses the strong-CCA client and one of the two proof distinguishers. -/
namespace Foundations.ThresholdGSROMCCA
open SigabaNeo Cslib Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ROM
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

private theorem wire_calls (sim : G × G × G → Hash Word) (g v : G) (sk : Fin N → ZMod q) :
    wire (fun _ => sim) (calls g v sk) =
      proofs sim v (fun i => power g (sk i)) (fun i => power v (sk i)) := by
  unfold calls proofs
  generalize List.finRange N = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mapM_cons,wire,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure,install] at ih ⊢
    simp only [ih]

noncomputable def judge {α : Type} (H : Word → Word) (pr : ZMod q → G × G × G → Hash Word)
    (B : Client q G α) := evalH H (wire pr B)

private theorem judge_bind {α β : Type} (H : Word → Word) (pr : ZMod q → G × G × G → Hash Word)
    (x : Client q G α) (k : α → Client q G β) :
    judge H pr (x >>= k) = (judge H pr x).bind fun a => judge H pr (k a) := by
  simp only [judge,wire,ProbOracleComp.simulate_bind,evalH,OracleComp.evalWith_bind]

private theorem judge_sample {α : Type} (H : Word → Word) (pr : ZMod q → G × G × G → Hash Word)
    (x : ProbComp α) : judge H pr (ProbOracleComp.sample x) = ProbComp.eval x := by
  simp only [judge,wire,ProbOracleComp.simulate_sample,evalH,OracleComp.evalWith,
    ProbOracleComp.interpret_sample,ProbComp.eval]

private theorem port_law (I : Suite G q) (g pk : G) (bit : Bool) (sk : Fin N → ZMod q)
    (H : Word → Word) (sim : G × G × G → Hash Word) (z : Query G) (s : Finset Word) :
    judge H (fun _ => sim) (clientPort I g pk bit sk z s) =
      host I H g pk bit [] (fun v => proofs sim v (fun i => power g (sk i)) (fun i => power v (sk i))) z s := by
  have jp {α : Type} (a : α) : judge H (fun _ : ZMod q => sim) (pure a) = PMF.pure a := rfl
  have ju {α : Type} (x : Hash α) : judge H (fun _ : ZMod q => sim) (publicCall x) = evalH H x := by
    unfold judge; rw [wire_public]
  cases z with
  | inl w =>
    unfold clientPort host
    rw [judge_bind]
    have hw : judge H (fun _ : ZMod q => sim) (ProbOracleComp.query (.inl w : PQuery q G)) =
        PMF.pure (H w) := by
      simp only [judge,wire,ProbOracleComp.simulate_query,install,evalH,OracleComp.evalWith,
        ProbOracleComp.interpret_query]
    rw [hw,PMF.pure_bind]; rfl
  | inr z =>
    cases z with
    | inl ms =>
      rcases ms with ⟨m,m',d⟩
      by_cases h : m.length=m'.length
      · simp only [clientPort,host,h,ite_true]
        rw [judge_bind,ju]; rfl
      · simp only [clientPort,host,h,ite_false,jp]
    | inr cd =>
      rcases cd with ⟨ct,d⟩
      by_cases h : d∈s
      · simp only [clientPort,host,h,ite_true,jp]
      · simp only [clientPort,host,h,ite_false]
        rw [judge_bind,ju]
        apply congrArg (PMF.bind _)
        funext ok
        cases ok
        · rfl
        · simp only [ite_true]
          rw [judge_bind]
          have hh := wire_calls sim g ct.1 sk
          unfold judge; rw [hh]; rfl

private theorem play_law {α : Type} (I : Suite G q) (g pk : G) (bit : Bool) (sk : Fin N → ZMod q)
    (H : Word → Word) (sim : G × G × G → Hash Word) (A : ProbOracleComp (Repl G (Reports G)) α)
    (s : Finset Word) : judge H (fun _ => sim) (play I g pk bit sk A s) =
      ProbOracleComp.runWith (host I H g pk bit [] (fun v => proofs sim v
        (fun i => power g (sk i)) (fun i => power v (sk i)))) A s := by
  induction A using ProbOracleComp.induction generalizing s with
  | pure a => rfl
  | sample_bind n k ih =>
    simp only [play,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.unifFin,
      OracleComp.interpret_query,StateT.bind,StateT.lift] at *
    change judge H _ (((ProbOracleComp.sample (ProbComp.unifFin n) : Client q G _) >>= fun a => pure (a,s)) >>=
      fun z => play I g pk bit sk (k z.1) z.2) = _
    simp only [bind_assoc,pure_bind,judge_bind,judge_sample,ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext (fun a => ih a s))
  | query_bind z k ih =>
    change judge H _ (clientPort I g pk bit sk z s >>= fun a => play I g pk bit sk (k a.1) a.2) = _
    rw [judge_bind,port_law,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    exact congrArg _ (funext (fun a => ih a.1 a.2))

theorem simulated_client (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (I : Suite G q) (H : Word → Word) (g : G) (sim : G × G × G → Hash Word)
    (A : Adv q L G) (b : Bool) :
    judge H (fun _ => sim) (proofClient p L I g A b) = hybrid I H g p L sim A b := by
  simp only [proofClient,hybrid,judge_bind,judge_sample,ProbComp.eval_uniform,play_law]
  rfl

noncomputable def accepts (d : PMF (Bool × Finset Word)) : ℝ := ((d.map Prod.fst) true).toReal

noncomputable def proofRate (h : ROM.Params) (pr : ZMod q → G × G × G → Hash Word)
    (B : Client q G (Bool × Finset Word)) :=
  accepts ((functionLaw h).bind fun H => judge H pr B)

noncomputable def strongRate (I : Suite G q) (h : ROM.Params) (g : G)
    (B : G → ProbOracleComp (Repl G (Option G)) Bool) (b : Bool) :=
  accepts ((functionLaw h).bind fun H => strong I H g B b)

/-- The real threshold experiment runs the witness-bearing proof client against the
honest prover. The proof distinguisher compares exactly this client under the two
proof handlers. The simulator in this statement makes ordinary public hash calls. -/
theorem transfer (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (I : Suite G q) (h : ROM.Params) (g : G)
    (order : ∀ v : G,v^q=1) (sim : G × G × G → Hash Word) (A : Adv q L G) :
    let B := proofClient p L I g A
    let S := reducer p L g sim A
    ∃ b : Bool, |proofRate h I.prove (B true) - proofRate h I.prove (B false)| ≤
      |strongRate I h g S true - strongRate I h g S false| +
        2*|proofRate h I.prove (B b) - proofRate h (fun _ => sim) (B b)| := by
  intro B S
  let r := fun b => proofRate h I.prove (B b)
  let t := fun b => proofRate h (fun _ => sim) (B b)
  have eq (b : Bool) : strongRate I h g S b = t b := by
    change accepts _ = accepts _
    congr 1
    rw [random_hybrid p L hL I h g order sim A b]
    simp only [t,B,proofRate,simulated_client]
  rw [eq,eq]
  change ∃ b : Bool, |r true-r false| ≤ |t true-t false|+2*|r b-t b|
  have h₁ := abs_sub_le (r true) (t true) (r false)
  have h₂ := abs_sub_le (t true) (t false) (r false)
  rw [abs_sub_comm (t false) (r false)] at h₂
  by_cases le : |r false-t false| ≤ |r true-t true|
  · exact ⟨true,by linarith⟩
  · exact ⟨false,by linarith⟩

end Foundations.ThresholdGSROMCCA
