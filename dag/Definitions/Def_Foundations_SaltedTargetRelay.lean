import Definitions.Def_Foundations_NativeSaltedSignature
import Definitions.Def_Foundations_SaltedReducerGame

/-! # The planted signing query in the native target-collision game

On the guessed legal query the reduction sends the original message to the
external TCR challenger. All other salts and all base signatures are sampled
locally. The challenger state is exactly the selected row of the honest run. -/
namespace Foundations.SaltedTargetRelay
open SigabaNeo Cslib Cslib.Probability.PMF
abbrev W := List Bool
abbrev Log := List (W × W)
abbrev Ch := fun _ : Fin 1 × W => W
noncomputable def salt (n : ℕ) : ProbComp W := List.ofFn <$> ProbComp.uniform (Fin n → Bool)
theorem saltLaw (n : ℕ) : (salt n).eval=uniformWord n := by
  simp [salt,ProbComp.eval_map,ProbComp.eval_uniform,uniformWord,BitString.uniformList]

noncomputable def choose (p : TCRHash.Params) (j n : ℕ) (m : W) : ProbOracleComp Ch W :=
  if j=n then ProbOracleComp.query (spec := Ch) (0,m) else ProbOracleComp.sample (salt p.keyLen)

theorem plant (p : TCRHash.Params) (j : ℕ) (l : Log) (m : W) (hm : TCRHash.IsMsg p m) :
    ProbOracleComp.runWith (TCRHash.tcrOracle p) (choose p j l.length m) l[j]? =
      (uniformWord p.keyLen).map fun r => (r,(l++[(m,r)])[j]?) := by
  by_cases e : j=l.length
  · subst j
    simp [choose,ProbOracleComp.runWith_query,List.getElem?_concat_length,TCRHash.tcrOracle,hm]
  · have eq (r : W) : (l++[(m,r)])[j]?=l[j]? := by
      by_cases h : j<l.length
      · exact List.getElem?_append_left h
      · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
    simp only [choose,e,ite_false,ProbOracleComp.runWith_sample,saltLaw,eq]

noncomputable def relay {α : Type} (p : TCRHash.Params) (j : ℕ) (sign : W → W → ProbComp W)
    (A : ProbOracleComp Ch α) (n : ℕ) : ProbOracleComp Ch α :=
  match A with
  | .pure a => pure a
  | .liftBind (.inl z) k => ProbOracleComp.sample (ProbComp.unifFin z) >>= fun i => relay p j sign (k i) n
  | .liftBind (.inr q) k =>
    if TCRHash.IsMsg p q.2 then do
      let r ← choose p j n q.2
      let v ← ProbOracleComp.sample (sign r q.2)
      relay p j sign (k (encodeTuple [v,r])) (n+1)
    else relay p j sign (k []) n

noncomputable def honest (p : TCRHash.Params) (sign : W → W → ProbComp W) (q : Fin 1 × W) (l : Log) :=
  if TCRHash.IsMsg p q.2 then (uniformWord p.keyLen).bind fun r =>
    (sign r q.2).eval.map fun v => (encodeTuple [v,r],l++[(q.2,r)])
  else PMF.pure ([],l)

theorem simulation {α : Type} (p : TCRHash.Params) (j : ℕ) (sign : W → W → ProbComp W)
    (A : ProbOracleComp Ch α) (l : Log) :
    ProbOracleComp.runWith (TCRHash.tcrOracle p) (relay p j sign A l.length) l[j]? =
      (ProbOracleComp.runWith (honest p sign) A l).map fun z => (z.1,z.2[j]?) := by
  induction A using ProbOracleComp.induction generalizing l with
  | pure a =>
    rw [show relay p j sign (pure a : ProbOracleComp Ch α) l.length = pure a from relay.eq_1 ..]
    simp [ProbOracleComp.runWith_pure]
  | sample_bind n k ih =>
    change ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => relay p j sign (k i) l.length) _ = _
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih]
  | query_bind q k ih =>
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind]
    by_cases h : TCRHash.IsMsg p q.2
    · change ProbOracleComp.runWith _ (if TCRHash.IsMsg p q.2 then _ else _) _ = _
      rw [if_pos h]
      change ProbOracleComp.runWith _ (choose p j l.length q.2 >>= _) _ = _
      rw [ProbOracleComp.runWith_bind,plant p j l q.2 h]
      simp only [PMF.bind_map,Function.comp_apply,ProbOracleComp.runWith_sample_bind,honest,h,ite_true,PMF.bind_bind]
      apply bind_congr_on_support; intro r _
      simp only [Function.comp_apply,pure_bind]
      apply bind_congr_on_support;intro v _
      change ProbOracleComp.runWith _ (relay p j sign (k (encodeTuple [v,r])) (l.length+1)) _ = (ProbOracleComp.runWith _ (k _) (l++[(q.2,r)])).map _
      simpa only [List.length_append,List.length_singleton] using ih (encodeTuple [v,r]) (l++[(q.2,r)])
    · change ProbOracleComp.runWith _ (if TCRHash.IsMsg p q.2 then _ else _) _ = _
      simp only [h,ite_false,honest,PMF.pure_bind]
      exact ih [] l

end Foundations.SaltedTargetRelay
