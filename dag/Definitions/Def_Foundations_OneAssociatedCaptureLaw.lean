import Definitions.Def_Foundations_OneAssociatedFrozenDriver
import Definitions.Def_Foundations_OneAssociatedSigningInline

/-! Equality between the frozen physical host and the one-use signing
trial, including its state and every malformed or unselected output. -/
namespace Foundations.OneAssociatedCaptureLaw
open Cslib SigabaNeo RejectionCIPhase RejectionCIForward OneAssociatedGame
open OneAssociatedSigningInline (host)
open OneAssociatedSemantic (P deny parse)
open OneAssociatedCandidate (Entry cipher)
noncomputable def final {α σ : Type} (T : ℕ) (r : α × Phase × List W × σ) :=
  (OneAssociatedWire.candidate ((output r.2.1).take T),r.2.2.2)
theorem empty (n : ℕ) : decodeArgs (n+1) []=none := by
  cases e : decodeArgs (n+1) [] with
  | none => rfl
  | some xs =>
    have h := EtM.decodeArgs_some e
    cases xs with
    | nil => simp at h
    | cons x xs => cases x <;> simp [Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame] at h
theorem neutral {σ : Type} (p : Params) (E : Impl Cipher.sig) (ke : W) (b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) (i : Fin 2) (s : List W × σ) : host p E ke b O (i,[]) s=PMF.pure ([],s) := by
  simp [host,parse,deny,empty 1,empty 2]
theorem missing : OneAssociatedWire.candidate []=[] := by simp [OneAssociatedWire.candidate,OneAssociatedWire.parse,OneAssociatedWire.pair,empty 1]
theorem frozen {α σ : Type} (p : Params) (E : Impl Cipher.sig) (ke : W) (b : Bool) (O : Fin 1 × W → StateT σ PMF W)
    (T : ℕ) (a : P 2 α) (q : W) (cs : List W) (u : σ) :
    (ProbOracleComp.runWith (OneAssociatedFrozenDriver.channel (host p E ke b O)) a (.inr q,cs,u)).map (final T)=
      PMF.pure (OneAssociatedWire.candidate (q.take T),u) := by
  induction a using ProbOracleComp.induction with
  | pure x => simp [final,output]
  | sample_bind n c ih => rw [ProbOracleComp.runWith_sample_bind,PMF.map_bind];simp [ih]
  | query_bind op c ih =>
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    have eq : OneAssociatedFrozenDriver.channel (host p E ke b O) op (.inr q,cs,u)=PMF.pure ([],.inr q,cs,u) := by
      simp [OneAssociatedFrozenDriver.channel,updated,advance,pending,neutral]
    rw [eq,PMF.pure_bind];exact ih []
theorem equivalent {α σ : Type} (p : Params) (E : Impl Cipher.sig) (ke : W) (b : Bool) (O : Fin 1 × W → StateT σ PMF W)
    (T : ℕ) (a : P 2 α) (bound : a.QueriesSatisfy (fun q => q.2.length≤T)) (rs : List Entry) (j : ℕ) (u : σ) :
    (ProbOracleComp.runWith (OneAssociatedFrozenDriver.channel (host p E ke b O)) a (.inl j,rs.map cipher,u)).map (final T)=
      ProbOracleComp.runWith O (OneAssociatedStop.select p E ke b a rs j) u := by
  induction a using PFunctor.FreeM.induction generalizing rs j u with
  | pure x =>
    change (PMF.pure (x,.inl j,rs.map cipher,u)).map (final T)=PMF.pure ([],u)
    simp [final,output,missing]
  | lift_bind op c ih =>
    obtain ⟨hq,hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp bound
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases op with n|q
    · rw [Split.runWith_liftBind_inl,PMF.map_bind,OneAssociatedStop.select]
      rw [Split.runWith_liftBind_inl]
      exact congrArg _ (funext fun i => ih i (hc i) rs j u)
    · rw [Split.runWith_liftBind_inr,OneAssociatedStop.select]
      by_cases op : q.1=0
      · simp only [op,ite_true,OneAssociatedFrozenDriver.channel,ne_eq,not_true_eq_false,decide_false,
          updated,Bool.false_eq_true,ite_false,pending,host]
        cases h : parse p q.2 (rs.map cipher) with
        | none =>
          simp only [h,PMF.pure_map,PMF.pure_bind]
          exact ih [] (hc []) rs j u
        | some value =>
          obtain ⟨l,r,d⟩ := value
          simp only [h,PMF.map_bind,PMF.map_comp,PMF.bind_bind,PMF.bind_map,Function.comp_def,
            ProbOracleComp.runWith_sample_bind,OneAssociatedStop.enc_eq]
          apply congrArg (PMF.bind _); funext ct
          rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
          apply congrArg (PMF.bind _);funext z
          exact ih _ (hc _) [⟨ct,z.1,d⟩] j z.2
      · cases j with
        | zero =>
          simp only [op,ite_false,OneAssociatedFrozenDriver.channel,ne_eq,not_false_eq_true,decide_true,
            updated,ite_true,advance,pending,Bool.false_eq_true,neutral,PMF.pure_map,PMF.pure_bind,ProbOracleComp.runWith_pure]
          rw [frozen,List.take_of_length_le hq];rfl
        | succ j =>
          simp only [op,ite_false,OneAssociatedFrozenDriver.channel,ne_eq,not_false_eq_true,decide_true,
            updated,ite_true,advance,pending,host,PMF.pure_map,PMF.pure_bind]
          exact ih _ (hc _) rs j u
end Foundations.OneAssociatedCaptureLaw
