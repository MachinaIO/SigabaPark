import Definitions.Def_Foundations_ThresholdGSROMCCA

/-! # Adaptive strong-CCA equality in the public share-proof hybrid
The two games agree for every fixed public hash table, hence for a shared lazy
random oracle sampled by completion. The reduction uses the public key and the
ordinary encryption/decryption/hash ports, with no access to the master exponent. -/
namespace Foundations.ThresholdGSROMCCA
open SigabaNeo Cslib Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ROM
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

private theorem decrypt_step (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (I : Suite G q) (H : Word → Word) (g : G) (order : ∀ v : G,v^q=1)
    (a : ZMod q) (r : Shamir.Randomness p) (sim : G × G × G → Hash Word) (bit : Bool)
    (ct : CT G) (d : Word) (s : Finset Word) :
    let pk := power g a
    let sk := Shamir.share p r a
    let O := host I H g pk bit none (fun v => pure (some (power v a)))
    ProbOracleComp.runWith O (translate p L g pk (fun j => sk j) sim (.inr (.inr (ct,d)))) s =
    host I H g pk bit [] (fun v => proofs sim v (fun i => power g (sk i))
      (fun i => power v (sk i))) (.inr (.inr (ct,d))) s := by
  intro pk sk O
  let z : Query G := .inr (.inr (ct,d))
  simp only [translate,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
  dsimp only [O,z,host]
  by_cases ban : d∈s
  · simp only [if_pos ban,PMF.pure_bind]; exact ProbOracleComp.runWith_pure .. 
  · simp only [if_neg ban,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext ok
    cases ok
    · simp only [Bool.false_eq_true,ite_false,PMF.pure_bind]; exact ProbOracleComp.runWith_pure ..
    · simp only [ite_true]
      have he : evalH H (pure (some (power ct.1 a)) : Hash (Option G)) =
          PMF.pure (some (power ct.1 a)) := rfl
      erw [he,PMF.pure_map,PMF.pure_bind]
      change ProbOracleComp.runWith O (liftHash _) s = _
      erw [run_lift I H g pk bit none (fun v => pure (some (power v a)))]
      have eq (v : G) := funext (publicShares_real p L hL v (order v) a r)
      erw [eq g,eq ct.1]
      rfl

theorem exact_hybrid (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (I : Suite G q) (H : Word → Word) (g : G)
    (order : ∀ v : G,v^q=1) (sim : G × G × G → Hash Word) (A : Adv q L G) (bit : Bool) :
    strong I H g (reducer p L g sim A) bit = hybrid I H g p L sim A bit := by
  unfold strong hybrid
  apply Probability.PMF.bind_congr_on_support
  intro a _
  let pk := power g a
  let view := fun (a : ZMod q) (r : Shamir.Randomness p) (j : L) => Shamir.share p r a j
  let O := host I H g pk bit none (fun v => pure (some (power v a)))
  let finish := fun w : L → ZMod q => ProbOracleComp.runWith O
    (ProbOracleComp.simulate (translate p L g pk w sim) (A pk (publicShares p L g pk w) w)) ∅
  have he := Shamir.view_indist_of_tailSampler p (Shamir.uniformTailSampler p) L
    (show ¬Shamir.authorized p L by unfold Shamir.authorized;omega) 0 a
  change PMF.map (view 0) _ = PMF.map (view a) _ at he
  have swap := congrArg (fun μ : PMF (L → ZMod q) => μ.bind finish) he
  simp only [PMF.bind_map] at swap
  unfold reducer
  rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,ProbComp.eval_uniform,PMF.bind_map]
  apply swap.trans
  apply Probability.PMF.bind_congr_on_support
  intro r _
  dsimp only [finish,Function.comp_apply]
  rw [ProbOracleComp.runWith_simulate O (translate p L g pk (view a r) sim)]
  have key := funext (publicShares_real p L hL g (order g) a r)
  rw [show publicShares p L g pk (view a r) = _ from key]
  congr 1
  funext z s
  cases z with
  | inl w => exact ProbOracleComp.runWith_query ..
  | inr z =>
    cases z with
    | inl m => rcases m with ⟨m,m',d⟩; exact ProbOracleComp.runWith_query ..
    | inr cd =>
      obtain ⟨ct,d⟩ := cd
      exact decrypt_step p L hL I H g order a r sim bit ct d s

abbrev Address (M : ℕ) := (j : Fin (M+1)) × (Fin j.val → Bool)

noncomputable def functionLaw (h : ROM.Params) : PMF (Word → Word) :=
  (Probability.PMF.uniformOfFintype (Address h.maxInput → (Fin h.outLen → Bool))).map fun t w =>
    if hw : w.length≤h.maxInput then
      List.ofFn (t ⟨⟨w.length,by omega⟩,fun i => w[i]⟩)
    else []

/-- Sample a single bounded random oracle for all parties, including the share simulator. -/
theorem random_hybrid (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (I : Suite G q) (h : ROM.Params) (g : G)
    (order : ∀ v : G,v^q=1) (sim : G × G × G → Hash Word) (A : Adv q L G) (bit : Bool) :
    ((functionLaw h).bind fun H => strong I H g (reducer p L g sim A) bit) =
      (functionLaw h).bind fun H => hybrid I H g p L sim A bit := by
  apply congrArg (PMF.bind (functionLaw h))
  funext H
  exact exact_hybrid p L hL I H g order sim A bit

end Foundations.ThresholdGSROMCCA
