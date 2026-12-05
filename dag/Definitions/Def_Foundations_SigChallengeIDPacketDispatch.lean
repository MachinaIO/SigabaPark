import Definitions.Def_Foundations_SigChallengeIDPacketRetirement

/-! # Complete request and session packet retirement law
The continuation receives a live-row token and submitted payload separately.
A rejected packet preserves the complete encoded session state.
-/
namespace Foundations.SigChallengeIDPacketDispatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigChallengeIDControlPorts (W)
open SigChallengeIDVerifierJournal (Row journal row)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDJournalFrame (outer staged word)
open SigChallengeIDPacketRetirement

structure Result where
  token : W
  payload : W
  rows : List Row
  provers : List (Option W)

noncomputable def result (ver p : Bool) (q : W) (rs : List Row) (ps : List (Option W)) : Result :=
  match decodeArgs 2 q with
  | some [i,z] =>
    if ver then
      let r := SigChallengeIDVerifierRetirePort.transition rs i
      ⟨r.1,z,r.2,ps⟩
    else if p then ⟨[],[],rs,ps⟩
    else
      let r := SigChallengeIDSlotInvariant.transition ps i
      ⟨r.1,z,rs,r.2⟩
  | _ => ⟨[],[],rs,ps⟩

theorem gate_run (ver p t : Bool) (B n : ℕ) (q vk saved : W) (rs : List Row) (ps : List (Option W))
    (hq : q.length≤B) (hp : ps.length≤B) (hj : (journal rs).length≤B) (h : SigChallengeIDVerifierRetire.good n rs) :
    let out := result ver p q rs ps
    (gate ver n B).run (halves (staged q [] p t vk saved (journal rs) (bits ps)) (fields q))=
      halves (staged q out.token p t vk saved (journal out.rows) (bits out.provers)) (spare out.payload) := by
  dsimp only
  have bad : ∀ i z : W,(gate ver n B).run (halves (staged q [] p t vk saved (journal rs) (bits ps))
      (SigChallengeIDRequestPacket.stage q [] i z false))=
      halves (staged q [] p t vk saved (journal rs) (bits ps)) (spare []) := by
    intro i z;rw [gate,run_ifBit,if_neg (by change ¬false=true;decide)];apply reject_run
  cases e : decodeArgs 2 q with
  | none => simpa [result,fields,e] using bad [] []
  | some xs =>
    obtain ⟨i,z,rfl⟩ := List.length_eq_two.mp (EtM.decodeArgs_some e).1
    have he := (EtM.decodeArgs_some e).2
    have hi' : i.length≤B := by rw [←he,PRFMAC.length_two] at hq;omega
    simp only [result,fields,e]
    rw [gate,run_ifBit,if_pos (by rfl)]
    cases ver
    · cases p
      · simp only [Bool.false_eq_true,ite_false,run_ifBit]
        rw [if_neg (by change ¬false=true;decide)]
        exact branch_run false n B q i z vk saved _ _ _ _ false t (prover_close B n i ps hi' hp)
      · simp only [Bool.false_eq_true,ite_false,ite_true,run_ifBit]
        rw [if_pos (by rfl)]
        exact reject_run ..
    · simp only [ite_true]
      exact branch_run true n B q i z vk saved _ _ _ _ p t (verifier_close B n i rs hi' h hj)

theorem shrink (rs : List Row) (i : ℕ) :
    ((rs.set i none).flatMap row).length≤(rs.flatMap row).length := by
  induction rs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => cases x <;> simp [row] <;> omega
    | succ i => simp only [List.set_cons_succ,List.flatMap_cons,List.length_append];exact Nat.add_le_add_left (ih i) _

theorem table_bounds (ver p : Bool) (q : W) (rs : List Row) (ps : List (Option W)) :
    let out := result ver p q rs ps
    (journal out.rows).length≤(journal rs).length ∧ out.provers.length=ps.length := by
  unfold result SigChallengeIDVerifierRetirePort.transition SigChallengeIDSlotInvariant.transition
  repeat' split
  all_goals first | exact ⟨le_rfl,rfl⟩ | exact ⟨le_rfl,List.length_set ..⟩ | exact ⟨by simp only [journal,List.length_append,List.length_set];exact Nat.add_le_add_left (shrink ..) _,rfl⟩

theorem law (ver p t : Bool) (B n : ℕ) (q vk saved : W) (rs : List Row) (ps : List (Option W))
    (hq : q.length≤B) (hv : vk.length≤B) (hs : saved.length≤B) (hp : ps.length≤B)
    (hj : (journal rs).length+1≤B) (h : SigChallengeIDVerifierRetire.good n rs) :
    let out := result ver p q rs ps
    (dispatch ver n B).run (initial q (word p t vk saved (journal rs) (bits ps)))=
      halves (outer q out.token (word p t vk saved (journal out.rows) (bits out.provers))) (spare out.payload) := by
  dsimp only
  have b := table_bounds ver p q rs ps
  rw [dispatch,run_seq,prep_run _ _ _ _ _ _ _ _ hq hv hs hj,run_seq,gate_run _ _ _ _ _ _ _ _ _ _ hq hp (by omega) h,left,
    SigChallengeIDJournalFrame.put_run _ _ _ _ _ _ _ _ _ hv hs (by omega) (by simpa [bits,b.2] using hp)]

end Foundations.SigChallengeIDPacketDispatch
