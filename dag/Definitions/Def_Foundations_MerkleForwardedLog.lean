import Definitions.Def_Foundations_MerkleSlotExperiment

/-! # Exact signing-host transcript of the adaptive Merkle simulator

Each signing request extends the leaf log and appends the subsequence of path
requests addressed to the planted slot. The joint law retains the attacker's
output, chronological node visits and every message submitted to the host. -/
namespace Foundations.MerkleForwardedLog
open Cslib IndexedSignatureTree MerkleTreeOracle MerkleTreePlantedNode
open MerkleSlotSimulation MerkleSlotConsistency MerkleIndexedForger
variable {I K S W C α : Type} [DecidableEq I]

def history (pub : ℕ → K) (serial : K → W) (g : ℕ) (log : Log I W) : List (I × W) :=
  log.reverseRecOn [] (fun past row prev => prev ++ calls pub serial g past row.1 row.2)

theorem snoc (pub : ℕ → K) (serial : K → W) (g : ℕ) (log : Log I W) (p : List I) (m : W) :
    history pub serial g (log++[(p,m)]) = history pub serial g log ++ calls pub serial g log p m := by
  simp [history,List.reverseRecOn_concat]

theorem mem_iff (pub : ℕ → K) (serial : K → W) (g : ℕ) (log : Log I W) (i : I) (w : W) :
    (i,w) ∈ history pub serial g log ↔ forwarded pub serial g log i w := by
  induction log using List.reverseRecOn with
  | nil => simp [history,forwarded]
  | append_singleton past row ih =>
    obtain ⟨p,m⟩ := row
    rw [snoc,List.mem_append,ih]
    constructor
    · rintro (⟨a,b,c,d,rfl,hh⟩|hh)
      · exact ⟨a,b,c,d++[(p,m)],by simp [List.append_assoc],hh⟩
      · exact ⟨past,p,m,[],by simp,hh⟩
    · rintro ⟨a,b,c,d,he,hh⟩
      cases d using List.reverseRecOn with
      | nil =>
        simp at he
        obtain ⟨rfl,rfl,rfl⟩ := he
        exact Or.inr hh
      | append_singleton ds e _ =>
        have he' : past++[(p,m)] = (a++[(b,c)]++ds)++[e] := by simpa [List.append_assoc] using he
        exact Or.inl ⟨a,b,c,ds,List.append_inj_left' he' rfl,hh⟩

def pubSlot (pool : ℕ → K × S) (pk : K) (g j : ℕ) := if j=g then pk else (pool j).1

theorem joint (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ) (serial : K → W)
    (sign : S → I → W → C) (A : ProbOracleComp (SignReply I W K C) α) (past : Log I W) :
    ProbOracleComp.runWith (fun q t => PMF.pure (MerkleSlotRequests.logged sign sk q t))
      (driver pool pk g serial sign (record A past) (order past))
      (history (pubSlot pool pk g) serial g past) =
    (ProbOracleComp.runWith (reference pool pk sk g serial sign) (record A past) (order past)).map
      (fun z => (z,history (pubSlot pool pk g) serial g z.1.2)) := by
  induction A using ProbOracleComp.induction generalizing past with
  | pure a =>
    change ProbOracleComp.runWith _ (pure ((a,past),order past)) _ = _
    rw [show record (pure a) past = pure (a,past) from record.eq_1 ..]
    simp [ProbOracleComp.runWith_pure]
  | sample_bind n k ih =>
    change ProbOracleComp.runWith _ (driver _ _ _ _ _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) _) _ = _
    simp only [driver,OracleComp.interpret_bind,ProbOracleComp.sample_unifFin,OracleComp.interpret_query,OracleComp.sumHandler]
    change ProbOracleComp.runWith _ ((ProbOracleComp.sample (ProbComp.unifFin n) >>= fun a => pure (a,order past)) >>=
      fun z => driver pool pk g serial sign (record (k z.1) past) z.2) _ =
      (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun a => record (k a) past) _).map _
    simp only [bind_assoc,pure_bind,ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih]
  | query_bind q k ih =>
    change ProbOracleComp.runWith _ (driver _ _ _ _ _ (ProbOracleComp.query q >>= _) _) _ = _
    simp only [driver,OracleComp.interpret_bind,ProbOracleComp.query,OracleComp.interpret_query,OracleComp.sumHandler]
    change ProbOracleComp.runWith _ (MerkleSlotSimulation.raw pool pk g serial sign q (order past) >>=
      fun z => driver pool pk g serial sign (record (k z.1) (past++[(q.2,q.1)])) z.2) _ =
      (ProbOracleComp.runWith _ (ProbOracleComp.query q >>= fun a => record (k a) (past++[(q.2,q.1)])) _).map _
    simp only [MerkleSlotSimulation.raw,bind_assoc,pure_bind,ProbOracleComp.runWith_bind,
      MerkleSlotRequests.trace pool pk sk,PMF.pure_bind,reference,ProbOracleComp.runWith_query,PMF.map_bind]
    have horder : order (past++[(q.2,q.1)]) = order past ++ touched [] q.2 := by simp [order]
    have hc : calls (pubSlot pool pk g) serial g past q.2 q.1 = MerkleSlotRequests.selected g (order past ++ touched [] q.2) (MerkleSlotRequests.entries (MerkleSlotSimulation.publicKey pool pk g (order past ++ touched [] q.2)) serial q.1 [] q.2) := by
      unfold calls
      rw [horder]
      rfl
    simpa only [snoc,horder,hc] using
      ih (signPath (paired pool pk sk g (order past ++ touched [] q.2)) serial sign q.1 [] q.2) (past++[(q.2,q.1)])

end Foundations.MerkleForwardedLog
