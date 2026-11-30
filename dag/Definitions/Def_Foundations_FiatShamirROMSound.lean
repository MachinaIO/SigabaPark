import Definitions.Def_Foundations_ROMNIZK
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-! # Fiat–Shamir soundness with a bounded random oracle
For the special-sound case of Boneh–Shoup Theorem 20.2, a false statement and a fixed
commitment admit at most one accepting challenge. Each fresh lazy sample hits such a challenge
with probability at most one over the challenge-space size. The verifier's final query costs
one extra sample, including when the adversary omitted that query. -/
namespace Foundations.FiatShamirROMSound
open SigabaNeo Cslib ROM SigmaProtocol
open scoped ENNReal

def target (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (u c : Word) : Prop :=
  ∃ (y : R.Y) (t z : Word), u = encodeTuple [R.encY y,t] ∧ ¬R.InL y ∧
    IsChal p c ∧ Accepting p I y t c z

theorem unique {R : Relation} {p : SigmaProtocol.Params} {I : SigabaNeo.Impl SigmaProtocol.sig}
    (ss : SpecialSound R p I) {u c d : Word}
    (hc : target R p I u c) (hd : target R p I u d) : c = d := by
  obtain ⟨y,t,z,rfl,hy,cl,az⟩ := hc
  obtain ⟨y',t',z',eq,_,dl,az'⟩ := hd
  have eqs := encodeTuple_injective eq
  simp only [List.cons.injEq,and_true] at eqs
  obtain ⟨rfl,rfl⟩ := And.intro (R.encY.injective eqs.1) eqs.2
  by_contra ne
  obtain ⟨w,hw⟩ := (extract p I y t c z d z').support_nonempty
  obtain ⟨x,_,hxy⟩ := ss y t c z d z' cl dl ne az az' w hw
  exact hy ⟨x,hxy⟩

def marked (E : Word → Word → Prop) (s : ROM.State) := ∃ e ∈ s.table, E e.1 e.2

theorem step (h : ROM.Params) (E : Word → Word → Prop) (ε : ℝ≥0∞)
    (rare : ∀ u, (uniformWord h.outLen).toOuterMeasure {c | E u c} ≤ ε)
    (b : Bool) (u : Word) (s : ROM.State) (clean : ¬marked E s) :
    (ROM.hash h b u s).toOuterMeasure {r | marked E r.2} ≤ ε := by
  have recTab : (record b s u).table = s.table := by cases b <;> rfl
  have clean' : ¬marked E (record b s u) := by simpa [marked,recTab] using clean
  by_cases valid : u.length ≤ h.maxInput
  · cases hit : s.table.lookup u with
    | none =>
      rw [hash_fresh _ _ _ _ valid hit, PMF.toOuterMeasure_map_apply]
      apply le_trans ((uniformWord h.outLen).toOuterMeasure.mono _) (rare u)
      intro c hc
      obtain ⟨e,he,ee⟩ := hc
      change e ∈ (u,c)::(record b s u).table at he
      rcases List.mem_cons.mp he with rfl | he
      · exact ee
      · exact (clean' ⟨e,he,ee⟩).elim
    | some a =>
      rw [hash_hit _ _ _ _ _ valid hit]
      simp [PMF.toOuterMeasure_pure_apply,clean']
  · simp [ROM.hash,valid,PMF.toOuterMeasure_pure_apply,clean']

/-- A candidate is parsed as the pair of statement and encoded commitment/response.
The query is framed to distinguish every pair of fields. -/
noncomputable def candidate (out : Word) : Option (Word × Word × Word) := do
  let [y,π] ← decodeArgs 2 out | none
  let [t,z] ← decodeArgs 2 π | none
  return (y,t,z)

abbrev Port := Fin 1 × Word

/-- The challenger appends the verifier's challenge lookup to the adversary's public calls.
All queries here use the public log, which the challenger never exposes. -/
noncomputable def client (A : Machine 1) (input : Word) :
    ProbOracleComp (fun _ : Port => Word) (Option (Word × Word × Word × Word)) :=
  (A.machine.runOracle A.time input) >>= fun out =>
    match candidate out with
    | none => pure none
    | some (y,t,z) => (fun c => some (y,t,z,c)) <$> ProbOracleComp.query (0,encodeTuple [y,t])

theorem client_bounded (A : Machine 1) (input : Word) :
    (client A input).IsQueryBounded (A.time+1) := by
  apply OracleComp.IsCostBounded.bind (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
  intro out
  split
  · exact OracleComp.IsCostBounded.pure ..
  · exact OracleComp.IsCostBounded.bind (m := 0) (ProbOracleComp.IsQueryBounded.query _) (fun _ => OracleComp.IsCostBounded.pure ..)

theorem table_bound {α : Type} (h : ROM.Params) (E : Word → Word → Prop) (ε : ℝ≥0∞)
    (rare : ∀ u, (uniformWord h.outLen).toOuterMeasure {c | E u c} ≤ ε)
    (P : ProbOracleComp (fun _ : Port => Word) α) (Q : ℕ) (hq : P.IsQueryBounded Q) :
    (ProbOracleComp.runWith (fun q : Port => ROM.hash h true q.2) P empty).toOuterMeasure
      {r | marked E r.2} ≤ Q * ε := by
  have bound := ProbOracleComp.toOuterMeasure_bad_le (handler := fun q : Port => ROM.hash h true q.2)
    (bad := marked E) (fun _ => 1) (fun _ => ε) 0
    (fun q s hs => by simpa using step h E ε rare true q.2 s hs)
    (fun _ _ _ _ _ _ => by simp) hq hq (s := empty) (by simp [marked,empty])
  simpa using bound

theorem rare_challenge {R : Relation} {p : SigmaProtocol.Params} {I : SigabaNeo.Impl SigmaProtocol.sig}
    (ss : SpecialSound R p I) (u : Word) :
    (uniformWord p.chalLen).toOuterMeasure {c | target R p I u c} ≤ 1/2^p.chalLen := by
  by_cases ex : ∃ c, target R p I u c
  · obtain ⟨c,hc⟩ := ex
    apply le_trans ((uniformWord p.chalLen).toOuterMeasure.mono (s₂ := {c}) ?_)
    · change (uniformWord p.chalLen).toOuterMeasure {c} ≤ _
      rw [PMF.toOuterMeasure_apply_singleton]
      exact BitString.uniformList_apply_le _ _
    · exact fun d hd => unique ss hd hc
  · push Not at ex
    simp [show {c | target R p I u c} = ∅ from Set.eq_empty_iff_forall_notMem.mpr ex]

/-- The verifier rejects a malformed pair or a coordinate exceeding the ROM domain. -/
def forgery (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) :
    Option (Word × Word × Word × Word) → Prop
  | none => False
  | some (yw,t,z,c) => (encodeTuple [yw,t]).length ≤ h.maxInput ∧
      ∃ y : R.Y, yw = R.encY y ∧ ¬R.InL y ∧ IsChal p c ∧ Accepting p I y t c z

theorem hash_member (h : ROM.Params) (b : Bool) (u : Word) (s : ROM.State)
    (valid : u.length ≤ h.maxInput) (r : Word × ROM.State) (hr : r ∈ (ROM.hash h b u s).support) :
    (u,r.1) ∈ r.2.table := by
  cases hit : s.table.lookup u with
  | none =>
    rw [hash_fresh _ _ _ _ valid hit] at hr
    obtain ⟨c,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact List.mem_cons_self ..
  | some c =>
    rw [hash_hit _ _ _ _ _ valid hit, PMF.mem_support_pure_iff] at hr
    subst r
    obtain ⟨l,k,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    have hm : (u,c) ∈ s.table := eq ▸ List.mem_append_right _ (List.mem_cons_self ..)
    cases b <;> exact hm

noncomputable def execution (h : ROM.Params) (A : Machine 1) (input : Word) :=
  ProbOracleComp.runWith (fun q : Port => ROM.hash h true q.2) (client A input) empty

theorem win_marks (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (A : Machine 1) (input : Word) (r) (hr : r ∈ (execution h A input).support)
    (win : forgery h R p I r.1) : marked (target R p I) r.2 := by
  simp only [execution,client,ProbOracleComp.runWith_bind,PMF.mem_support_bind_iff] at hr
  obtain ⟨a,_,ha⟩ := hr
  split at ha
  · rw [ProbOracleComp.runWith_pure,PMF.mem_support_pure_iff] at ha
    subst r; exact win.elim
  · rename_i yw t z _
    rw [ProbOracleComp.runWith_map,ProbOracleComp.runWith_query] at ha
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    obtain ⟨len,y,rfl,hy,hc,hz⟩ := win
    exact ⟨(_,v.1),hash_member h true _ _ len v hv,y,t,z,rfl,hy,hc,hz⟩

theorem sound_bound (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (len : h.outLen=p.chalLen) (ss : SpecialSound R p I) (A : Machine 1) (input : Word) :
    (execution h A input).toOuterMeasure {r | forgery h R p I r.1} ≤
      (A.time+1 : ℕ) * ((1 : ℝ≥0∞)/2^p.chalLen) := by
  have sub : {r | forgery h R p I r.1} ∩ (execution h A input).support ⊆
      {r | marked (target R p I) r.2} := fun r hr => win_marks h R p I A input r hr.2 hr.1
  have crop := (execution h A input).toOuterMeasure_apply_inter_support {r | forgery h R p I r.1}
  rw [← crop]
  exact ((execution h A input).toOuterMeasure.mono sub).trans
    (table_bound h _ _ (fun u => len ▸ rare_challenge ss u) _ _ (client_bounded A input))

end Foundations.FiatShamirROMSound
