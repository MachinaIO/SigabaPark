import Definitions.Def_Foundations_NonceCounterSchedule
import Definitions.Def_Foundations_NonceCipher
import CslibFrontier.Languages.Probabilistic.RandomOracle

/-! Sampling a key or pad only when a fresh nonce is accepted. The returned
state retains the complete accepted nonce history, including its order. -/
namespace Foundations.FreshNonceHybrid
open Cslib SigabaNeo Probability.PMF

abbrev Query := Fin 1 × List Bool
abbrev Word := List Bool
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Finite K]

/-- A parsing failure or a reused nonce returns the empty word and leaves the
nonce available exactly when it was available before the query. -/
noncomputable def handler (parse : Query → Option (ι × Word))
    (reply : ι → Word → PMF Word) : Query → StateT (List ι) PMF Word := fun q used =>
  match parse q with
  | none => PMF.pure ([],used)
  | some (i,m) => if i ∈ used then PMF.pure ([],used) else (reply i m).map (·,i::used)

theorem fresh {α : Type} (D : ι → PMF K) (parse : Query → Option (ι × Word))
    (enc : K → Word → PMF Word) (P : ProbOracleComp (fun _ : Query => Word) α)
    (cache : ι → Option K) (used : List ι) (hc : ∀ i, i ∉ used → cache i = none) :
    (RandomOracle.complete D cache).bind (fun f => ProbOracleComp.runWith
      (handler parse (fun i => enc (f i))) P used) =
    ProbOracleComp.runWith (handler parse (fun i m => (D i).bind fun k => enc k m)) P used := by
  induction P using ProbOracleComp.induction generalizing cache used with
  | pure a => simp
  | sample_bind j cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    rw [PMF.bind_comm]
    apply congrArg _
    funext x
    exact ih x cache used hc
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    cases hp : parse q with
    | none => simpa only [handler,hp,PMF.pure_bind] using ih [] cache used hc
    | some v =>
      rcases v with ⟨i,m⟩
      by_cases hu : i ∈ used
      · simpa only [handler,hp,if_pos hu,PMF.pure_bind] using ih [] cache used hc
      simp only [handler,hp,if_neg hu,PMF.bind_map,PMF.bind_bind]
      let O := fun f : ι → K => handler parse (fun j => enc (f j))
      let next := fun (k : K) (f : ι → K) => (enc k m).bind fun y =>
        ProbOracleComp.runWith (O f) (cont y) (i::used)
      have he := congrArg (fun μ : PMF (K × (ι → K)) => μ.bind (fun z => next z.1 z.2))
        (RandomOracle.answer_complete D cache i)
      simp only [monad_bind_eq_bind,RandomOracle.answer_of_none D cache i (hc i hu),
        PMF.bind_bind,PMF.bind_map,Function.comp_def] at he
      change (RandomOracle.complete D cache).bind (fun f => next (f i) f) = _
      rw [← he]
      apply congrArg _
      funext k
      unfold next
      rw [PMF.bind_comm]
      apply congrArg _
      funext y
      apply ih
      intro j hj
      have hji : j ≠ i := by intro he; apply hj; simp [he]
      rw [Function.update_of_ne hji]
      apply hc
      intro hj'
      exact hj (.tail _ hj')

theorem empty {α : Type} (D : ι → PMF K) (parse : Query → Option (ι × Word))
    (enc : K → Word → PMF Word) (P : ProbOracleComp (fun _ : Query => Word) α) :
    (pi D).bind (fun f => ProbOracleComp.runWith (handler parse (fun i => enc (f i))) P []) =
      ProbOracleComp.runWith (handler parse (fun i m => (D i).bind fun k => enc k m)) P [] :=
  fresh D parse enc P (fun _ => none) [] (fun _ _ => rfl)

end Foundations.FreshNonceHybrid
