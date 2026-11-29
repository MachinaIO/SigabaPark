import Definitions.Def_Foundations_Cipher

/-!
# Perfect security implies semantic security

Boneh–Shoup (v0.6), Example 2.9 (p. 17): a perfectly secure cipher has `SSadv[A, E] = 0` for
every adversary, so it is semantically secure (the book states it for deterministic ciphers; the
proof here covers a probabilistic `E` as well, with perfect security in the form of
`Cipher.PerfectlySecure`). Here, for the primitives `Foundations.ShannonCipher` and `Foundations.Cipher`
of `Def_Foundations_Cipher`:

* `Cipher.ssExp_eq_of_perfectlySecure`: for a perfectly secure implementation, the two
  experiments of Attack Game 2.1 have the **same law** (output and final challenger state), for
  every adversary.
* `Cipher.semanticallySecure_of_perfectlySecure`: hence `SemanticallySecure` at every `λ`.

The argument is the book's: the challenger uses its key only to answer the first well-formed
query, and the law of that answer, `E(k, m_b)` for a uniform `k`, does not depend on `b`. It rests
on a generic lemma about stateful oracles that use a secret once (`bind_runWith_oneShot`): if the
oracles `O b k` answer `[]` after their first answer (state `true`), and at state `false` either
answer `[]` without changing state or answer from a law `g b k` with `μ.bind (g false) =
μ.bind (g true)`, then averaging the run of any oracle program over `k ← μ` gives the same law for
`b = false` and `b = true`.
-/

namespace Foundations

open SigabaNeo Cslib

namespace OneShot

variable {Q α : Type}

/-- Two oracles that answer `[]` from the state `true`, and stay there, run every program alike
from that state. -/
theorem runWith_done_congr (O O' : Q → StateT Bool PMF (List Bool))
    (hO : ∀ q, O q true = PMF.pure ([], true)) (hO' : ∀ q, O' q true = PMF.pure ([], true))
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ProbOracleComp.runWith O P true = ProbOracleComp.runWith O' P true := by
  induction P using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_query]
    erw [hO q, hO' q]
    rw [PMF.pure_bind, PMF.pure_bind]
    exact ih []

/-- **One-shot secrets.** Oracles `O b k` that answer `[]` once they have answered (state `true`),
and at state `false` either answer `[]` without changing state, or answer from a law `g b k` and
move to `true`, where `μ.bind (g false) = μ.bind (g true)`: averaged over `k ← μ`, every oracle
program has the same joint law of output and final state against `O false k` and `O true k`. -/
theorem bind_runWith_oneShot {K : Type} (μ : PMF K) (O : Bool → K → Q → StateT Bool PMF (List Bool))
    (hdone : ∀ b k q, O b k q true = PMF.pure ([], true))
    (hfresh : ∀ q, (∀ b k, O b k q false = PMF.pure ([], false)) ∨
      ∃ g : Bool → K → PMF (List Bool),
        (∀ b k, O b k q false = (g b k).map (fun c => (c, true))) ∧
          μ.bind (g false) = μ.bind (g true))
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    μ.bind (fun k => ProbOracleComp.runWith (O false k) P false) =
      μ.bind (fun k => ProbOracleComp.runWith (O true k) P false) := by
  induction P using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    rw [PMF.bind_comm, PMF.bind_comm μ]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases hfresh q with h | ⟨g, hg, hμ⟩
    · have e : ∀ b k, (O b k q false).bind
          (fun x => ProbOracleComp.runWith (O b k) (cont x.1) x.2) =
          ProbOracleComp.runWith (O b k) (cont []) false := by
        intro b k
        erw [h b k]
        rw [PMF.pure_bind]
      simp only [e]
      exact ih []
    · let G : List Bool → PMF (α × Bool) := fun c =>
        ProbOracleComp.runWith (fun _ _ => PMF.pure ([], true)) (cont c) true
      have e : ∀ b k, (O b k q false).bind
          (fun x => ProbOracleComp.runWith (O b k) (cont x.1) x.2) = (g b k).bind G := by
        intro b k
        erw [hg b k]
        rw [PMF.bind_map]
        congr 1
        funext c
        exact runWith_done_congr _ _ (hdone b k) (fun _ => rfl) (cont c)
      simp only [e]
      rw [← PMF.bind_bind, ← PMF.bind_bind, hμ]

end OneShot

namespace Cipher

/-- **For a perfectly secure cipher, the two experiments of Attack Game 2.1 have the same law.** -/
theorem ssExp_eq_of_perfectlySecure (p : Params) (impl : Impl sig) (h : PerfectlySecure p impl)
    (A : Machine 1) : ssExp p impl false A = ssExp p impl true A := by
  unfold ssExp Machine.runWith
  refine OneShot.bind_runWith_oneShot (uniformWord p.keyLen) (fun b k => ssOracle p impl b k)
    (fun b k q => by simp [ssOracle]) (fun q => ?_) _
  rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
  · exact Or.inl fun b k => by simp [ssOracle, hq]
  · exact Or.inl fun b k => by simp [ssOracle, hq]
  · exact Or.inl fun b k => by simp [ssOracle, hq]
  · by_cases hv : IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length
    · refine Or.inr ⟨fun b k => enc p impl k (if b then m₁ else m₀), fun b k => ?_, ?_⟩
      · simp [ssOracle, hq, hv]
      · exact h m₀ m₁ hv.1 hv.2.1
    · exact Or.inl fun b k => by simp [ssOracle, hq, hv]
  · exact Or.inl fun b k => by simp [ssOracle, hq]

/-- **Perfect security implies semantic security** (at every `λ`): the advantage is `0`. -/
theorem semanticallySecure_of_perfectlySecure (p : Params) (impl : Impl sig)
    (h : PerfectlySecure p impl) : SemanticallySecure p impl := by
  intro A
  unfold IndistBits
  rw [ssExp_eq_of_perfectlySecure p impl h A, sub_self]
  simp

end Cipher

end Foundations
