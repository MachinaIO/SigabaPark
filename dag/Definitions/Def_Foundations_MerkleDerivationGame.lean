import Definitions.Def_Foundations_MerklePrefixGame
import CslibFrontier.Probability.Product

/-! # Merkle nonce-signature security through the key-derivation PRF

The distinguisher generates the root independently and answers each path
with oracle queries for its internal children. It applies the real forgery
test to the resulting adaptive transcript, including the nonce conditions.
Its ideal oracle is a uniform function on padded prefix addresses. -/
namespace Foundations.MerkleDerivationGame
open Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleTreeOracle MerkleSlotExperiment
open MerkleIndexedForger MerkleTranscriptAtom MerkleSlotExtraction MerklePrefixGame
variable {I K S W C Coins α : Type} [DecidableEq I] [Fintype I] [Fintype Coins] [Nonempty Coins]
abbrev Addr (d : ℕ) (I : Type) := Fin d → Option I
abbrev Reply (d : ℕ) (I Coins : Type) := fun _ : Addr d I => Coins

noncomputable def evaluate (gen : Coins → K × S) (serial : K → W) (sign : S → I → W → C)
    (d Q : ℕ) (verify : K → I → W → C → Prop) (A : Attacker I K W C)
    (tree : List I → K × S) :=
  (MerklePrefixCoins.atomGame tree serial sign (attach A)).map (test (accepts serial verify d Q))

noncomputable def scheme (gen : Coins → K × S) (serial : K → W) (sign : S → I → W → C)
    (d Q : ℕ) (verify : K → I → W → C → Prop) (A : Attacker I K W C) (tables : PMF (Addr d I → Coins)) :=
  (uniformOfFintype Coins).bind fun r => tables.bind fun t =>
    evaluate gen serial sign d Q verify A (keys (gen r) gen (t ∘ address d))

theorem recordLaw (tree : List I → K × S) (serial : K → W) (sign : S → I → W → C)
    (A : ProbOracleComp (SignReply I W K C) α) (l : Log I W) :
    (ProbOracleComp.runWith (fun (q : W × List I) (s : Unit) => PMF.pure (signPath tree serial sign q.1 [] q.2,s))
        (record A l) ()).map Prod.fst = ProbOracleComp.runWith (logger (byNode tree serial sign)) A l := by
  induction A using ProbOracleComp.induction generalizing l with
  | pure a =>
    rw [show record (pure a) l = pure (a,l) from record.eq_1 ..];simp [ProbOracleComp.runWith_pure]
  | sample_bind n k ih =>
    change (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => record (k i) l) _).map _ = _
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih]
  | query_bind q k ih =>
    change (ProbOracleComp.runWith _ (ProbOracleComp.query q >>= fun a => record (k a) (l++[(q.2,q.1)])) _).map _ = _
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,logger,byNode,PMF.pure_bind,ih]

noncomputable def client (gen : Coins → K × S) (serial : K → W) (sign : S → I → W → C)
    (d Q : ℕ) (verify : K → I → W → C → Prop) (A : Attacker I K W C) (r : Coins) :=
  (test (accepts serial verify d Q)) <$> ProbOracleComp.simulate
    (fun (q : W × List I) => answer gen serial sign q.1 [] (gen r) q.2) (record (attach A (gen r).1) [])

noncomputable def distinguish (gen : Coins → K × S) (serial : K → W) (sign : S → I → W → C)
    (d Q : ℕ) (verify : K → I → W → C → Prop) (A : Attacker I K W C) : ProbOracleComp (Reply d I Coins) Bool :=
  ProbOracleComp.sample (ProbComp.uniform Coins) >>= fun r =>
    ProbOracleComp.simulate (fun v => ProbOracleComp.query (address d v)) (client gen serial sign d Q verify A r)

noncomputable def experiment {d : ℕ} (tables : PMF (Addr d I → Coins)) (D : ProbOracleComp (Reply d I Coins) Bool) :=
  tables.bind fun t => (ProbOracleComp.runWith (fun q (s : Unit) => PMF.pure (t q,s)) D ()).map Prod.fst

theorem simulation (gen : Coins → K × S) (serial : K → W) (sign : S → I → W → C)
    (d Q : ℕ) (verify : K → I → W → C → Prop) (A : Attacker I K W C) (tables : PMF (Addr d I → Coins)) :
    experiment tables (distinguish gen serial sign d Q verify A) = scheme gen serial sign d Q verify A tables := by
  simp only [experiment,distinguish,scheme,ProbOracleComp.runWith_sample_bind,ProbComp.eval_uniform,PMF.map_bind]
  rw [PMF.bind_comm]
  apply bind_congr_on_support
  intro r _
  apply bind_congr_on_support
  intro t _
  rw [ProbOracleComp.runWith_simulate]
  have hor : (fun q => ProbOracleComp.runWith (fun a (s : Unit) => PMF.pure (t a,s)) (ProbOracleComp.query (address d q))) = MerkleTreeOracle.oracle (t ∘ address d) := by
    funext q s
    rw [ProbOracleComp.runWith_query]
    rfl
  rw [hor]
  change (ProbOracleComp.runWith (MerkleTreeOracle.oracle (t ∘ address d)) (client gen serial sign d Q verify A r) ()).map _ = _
  simp only [client,ProbOracleComp.runWith_map,transcript,PMF.map_comp]
  unfold evaluate MerklePrefixCoins.atomGame
  rw [← recordLaw]
  rw [PMF.map_comp];rfl

theorem ideal (gen : Coins → K × S) (serial : K → W) (sign : S → I → W → C)
    (d Q : ℕ) (hd : 0<d) (verify : K → I → W → C → Prop) (A : Attacker I K W C) :
    scheme gen serial sign d Q verify A (uniformOfFintype (Addr d I → Coins)) =
      (eager gen serial sign d A).map (test (accepts serial verify d Q)) := by
  simp only [scheme,eager,PMF.map_bind]
  let F := fun (t : Addr d I → Coins) => evaluate gen serial sign d Q verify A (fun v => gen (t (address d v)))
  change _ = (uniformOfFintype _).bind F
  rw [bind_uniformOfFintype_update (address d ([] : List I)) F]
  apply bind_congr_on_support;intro r _
  apply bind_congr_on_support;intro t _
  apply congrArg (evaluate gen serial sign d Q verify A)
  funext v
  cases v with
  | nil => simp [keys]
  | cons i p =>
    have hn : address d (i::p) ≠ address d [] := by
      intro he
      have := congrFun he ⟨0,hd⟩
      simp [address] at this
    simp [keys,Function.update_of_ne hn]

theorem security (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I → W → C)
    (verify : K → I → W → C → Prop) (A : Attacker I K W C) (prf : PMF (Addr d I → Coins)) :
    let D := distinguish gen serial sign d Q verify A
    let U := uniformOfFintype (Addr d I → Coins)
    ((scheme gen serial sign d Q verify A prf) true).toReal ≤
      |((experiment prf D) true).toReal-((experiment U D) true).toReal| +
      (Q*d : ℕ)*((MerkleIndexedGame.signatureGame gen fallback (Q*d) serial sign verify A) true).toReal := by
  dsimp only
  rw [simulation,simulation,ideal gen serial sign d Q hd]
  have bound := MerklePrefixGame.security gen fallback d Q hd serial hinj sign verify A
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) bound
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at h
  linarith [le_abs_self (((scheme gen serial sign d Q verify A prf) true).toReal -
    (((eager gen serial sign d A).map (test (accepts serial verify d Q))) true).toReal)]

end Foundations.MerkleDerivationGame
