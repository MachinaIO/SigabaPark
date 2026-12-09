import Definitions.Def_Foundations_ThresholdGSProgrammedReconstruction

/-! # The strong-CCA hybrid with a common programmable hash in Theorem 22.9
The ordinary challenger retains the master secret and blacklist. Encryption and
ciphertext verification run their actual hash programs. On successful decryption
the reducer receives the single strong response and simulates the complete share
vector using the same mutable proof/hash environment. This intermediate game
makes the interaction between the proof simulator and the challenger explicit. -/
namespace Foundations.ThresholdGSSharedStrong
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdElGamalFull ThresholdGSProgrammedReconstruction
open ThresholdGSProgrammedShares Cslib.Crypto.Protocols.SecretSharing
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G] {S : Type}

abbrev Store (S : Type) := Finset Word × S

noncomputable def ordinary (I : Suite G q) (H : Word → StateT S PMF Word) (g pk : G)
    (bit : Bool) (decrypt : G → G) :
    (z : Query G) → StateT (Store S) PMF (Repl G (Option G) z)
  | .inl x, (ban,s) => (H x s).map fun r => (r.1,ban,r.2)
  | .inr (.inl (m,m',d)), (ban,s) =>
    if m.length=m'.length then
      (ProbOracleComp.runWith H (enc I g pk (if bit then m' else m) d) s).map
        fun r => (some r.1,insert d ban,r.2)
    else PMF.pure (none,ban,s)
  | .inr (.inr (ct,d)), (ban,s) =>
    if d∈ban then PMF.pure (none,ban,s) else
      (ProbOracleComp.runWith H (checkCT I ct d) s).map fun r =>
        (if r.1 then some (decrypt ct.1) else none,ban,r.2)

noncomputable def expand (O : (z : Query G) → StateT (Store S) PMF (Repl G (Option G) z))
    (reply : G → G → StateT S PMF (Reports G)) :
    (z : Query G) → StateT (Store S) PMF (Repl G (Reports G) z)
  | .inl x => O (.inl x)
  | .inr (.inl c) => O (.inr (.inl c))
  | .inr (.inr (ct,d)) => fun s =>
    (O (.inr (.inr (ct,d))) s).bind fun r =>
      match r.1 with
      | none => PMF.pure ([],r.2)
      | some w => (reply ct.1 w r.2.2).map fun y => (y.1,r.2.1,y.2)

noncomputable def reduced (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (code : G ↪ Word) (issue : Word → StateT S PMF Word) (I : Suite G q)
    (H : Word → StateT S PMF Word) (g : G) (bit : Bool) (A : Adv q L G) (start : S) := do
  let a ← Probability.PMF.uniformOfFintype (ZMod q)
  let pk := power g a
  let r ← Probability.PMF.uniformOfFintype (Shamir.Randomness p)
  let c := fun j : L => Shamir.share p r 0 j
  let O := ordinary I H g pk bit (fun v => power v a)
  ProbOracleComp.runWith (expand O (fun v w => reconstruct p L code issue g pk v w c))
    (A pk (publicShares p L g pk c) c) (∅,start)

noncomputable def hybrid (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (code : G ↪ Word) (issue : Word → StateT S PMF Word) (I : Suite G q)
    (H : Word → StateT S PMF Word) (g : G) (bit : Bool) (A : Adv q L G) (start : S) := do
  let a ← Probability.PMF.uniformOfFintype (ZMod q)
  let r ← Probability.PMF.uniformOfFintype (Shamir.Randomness p)
  let sk := Shamir.share p r a
  let pk := power g a
  let commit := fun i => power g (sk i)
  let O := ordinary I H g pk bit (fun v => power v a)
  ProbOracleComp.runWith (expand O (fun v _ => answers code issue v commit (fun i => power v (sk i))))
    (A pk commit (fun j => sk j)) (∅,start)

theorem shared_hybrid (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (code : G ↪ Word) (issue : Word → StateT S PMF Word)
    (I : Suite G q) (H : Word → StateT S PMF Word) (g : G) (order : ∀ v : G,v^q=1)
    (bit : Bool) (A : Adv q L G) (start : S) :
    reduced p L code issue I H g bit A start = hybrid p L code issue I H g bit A start := by
  unfold reduced hybrid
  apply congrArg (PMF.bind _)
  funext a
  let pk := power g a
  let view := fun (b : ZMod q) (r : Shamir.Randomness p) (j : L) => Shamir.share p r b j
  let O := ordinary I H g pk bit (fun v => power v a)
  let finish := fun c : L → ZMod q => ProbOracleComp.runWith
    (expand O fun v w => reconstruct p L code issue g pk v w c)
    (A pk (publicShares p L g pk c) c) (∅,start)
  have he := Shamir.view_indist_of_tailSampler p (Shamir.uniformTailSampler p) L
    (show ¬Shamir.authorized p L by unfold Shamir.authorized; omega) 0 a
  change PMF.map (view 0) _=PMF.map (view a) _ at he
  have swap := congrArg (fun μ : PMF (L → ZMod q) => μ.bind finish) he
  simp only [PMF.bind_map] at swap
  apply swap.trans
  apply congrArg (PMF.bind _)
  funext r
  have shares (v : G) := funext (publicShares_real p L hL v (order v) a r)
  dsimp only [finish,Function.comp_apply,view,pk,O,reconstruct]
  rw [shares g]
  congr 1
  funext z st
  rcases st with ⟨ban,s⟩
  cases z with
  | inl x => rfl
  | inr z =>
    cases z with
    | inl ms => rfl
    | inr d =>
      rcases d with ⟨ct,d⟩
      simp only [expand,ordinary]
      split
      · simp
      · rw [PMF.bind_map,PMF.bind_map]
        apply congrArg (PMF.bind _)
        funext out
        rcases out with ⟨ok,t⟩
        cases ok
        · rfl
        · simp [Function.comp_def,shares ct.1]

end Foundations.ThresholdGSSharedStrong
