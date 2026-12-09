import Definitions.Def_Foundations_FSUniformSession

/-! # Fixed-capacity local random-oracle service for native soundness replay
In-domain calls execute the persistent table machine. The caller takes the
reply and next table from its serialized output. An overlength input records
the submission and returns the empty reply. The capacity is chosen once from
the public query budget and ROM parameters. -/
namespace Foundations.FSLocalHash
open Cslib SigabaNeo ROM FSHistorySound FSSavedRun FiatShamirROMSound
open scoped ENNReal

def Good (h : ROM.Params) (i : ℕ) (s : ROM.State) :=
  s.table.length≤ i ∧ (FSCacheTape.wire s.table).length≤ i*FSPrefixSpace.perEntry h

theorem initial (h : ROM.Params) : Good h 0 empty := by simp [Good,empty,FSCacheTape.wire,FSCacheTape.tagged,encodeTuple]
theorem mono (h : ROM.Params) {i N : ℕ} (le : i≤N) {s : ROM.State} (hs : Good h i s) : Good h N s :=
  ⟨hs.1.trans le,hs.2.trans (Nat.mul_le_mul_right _ le)⟩

theorem grow (h : ROM.Params) (q : Port) (s : ROM.State) (i : ℕ) (hs : Good h i s)
    (r : Word × ROM.State) (mem : r ∈ (O h q s).support) : Good h (i+1) r.2 := by
  obtain ⟨a,b⟩ := FSPrefixSpace.grow h q s r mem
  obtain ⟨c,d⟩ := hs
  unfold Good;rw [Nat.succ_mul];omega

noncomputable def service (h : ROM.Params) (N : ℕ) (q : Port) (s : ROM.State) : PMF (Word × ROM.State) :=
  if q.2.length≤h.maxInput then
    ((FSCacheTape.machine N (FSPrefixSpace.room h N) h.outLen).run
      (encodeTuple [q.2,FSCacheTape.wire s.table])).map (FSNativeSession.unpack s q)
  else PMF.pure ([],record true s q.2)

theorem unpack (s : ROM.State) (q : Port) (v : Word) (T : Table) :
    FSNativeSession.unpack s q (encodeTuple [v,FSCacheTape.wire T])=(v,{record true s q.2 with table:=T}) := by
  unfold FSNativeSession.unpack
  rw [show 2=[v,FSCacheTape.wire T].length from rfl,decodeTuple_encodeTuple]
  simp only [List.getD_cons_zero,List.getD_cons_succ]
  let en : Table ↪ Word := ⟨FSCacheTape.wire,FSNativeSession.wire_inj⟩
  have eq : decodeBy en (en T)=some T := by simp [decodeBy]
  change (_, {record true s q.2 with table:=(decodeBy en (en T)).getD []})=_
  rw [eq];rfl

theorem law (h : ROM.Params) (N : ℕ) (q : Port) (s : ROM.State) (hs : Good h N s) :
    service h N q s=O h q s := by
  by_cases valid : q.2.length≤h.maxInput
  · rw [service,if_pos valid,FSCacheTape.hash_law h true N (FSPrefixSpace.room h N) s q.2 valid hs.1
      (by unfold FSPrefixSpace.room;omega) (by unfold FSPrefixSpace.room;omega)
      (by have hb := hs.2;unfold FSPrefixSpace.room;omega),PMF.map_comp]
    cases ht : s.table.lookup q.2 with
    | none =>
      rw [O,hash_fresh _ _ _ _ valid ht,PMF.map_comp]
      congr 1;funext c;simp only [Function.comp_apply,unpack];rfl
    | some v =>
      rw [O,hash_hit _ _ _ _ _ valid ht,PMF.pure_map]
      congr 1;exact unpack s q v s.table
  · simp [service,O,ROM.hash,valid]

theorem run {α} (h : ROM.Params) (N : ℕ) {P : Split.Prog Port Word α} {n : ℕ} (qb : P.IsQueryBounded n)
    (i : ℕ) (fit : i+n≤N) (s : ROM.State) (good : Good h i s) :
    ProbOracleComp.runWith (service h N) P s = ProbOracleComp.runWith (O h) P s := by
  induction qb generalizing i s with
  | pure a n => rfl
  | liftBind op k n _ ih =>
    cases op with
    | inl t =>
      calc _ = _ := Split.runWith_liftBind_inl (service h N) t k s
           _ = _ := congrArg (PMF.bind _) (funext fun r => ih r i fit s good)
           _ = _ := (Split.runWith_liftBind_inl (O h) t k s).symm
    | inr q =>
      apply (Split.runWith_liftBind_inr (service h N) q k s).trans
      apply Eq.trans _ (Split.runWith_liftBind_inr (O h) q k s).symm
      rw [law h N q s (mono h (by omega) good)]
      apply Probability.PMF.bind_congr_on_support
      intro r hr
      exact ih r.1 (i+1) (by simp at fit;omega) r.2 (grow h q s i good r hr)

theorem pause_eq {α} (h : ROM.Params) (N : ℕ) {P : Split.Prog Port Word α} {n : ℕ} (qb : P.IsQueryBounded n)
    (i : ℕ) (fit : i+n≤N) (s : ROM.State) (good : Good h i s) (j : ℕ) :
    pause (service h N) P s j = pause (O h) P s j := by
  induction qb generalizing i s j with
  | pure a n => rfl
  | liftBind op k n _ ih =>
    cases op with
    | inl t =>
      change (ProbComp.unifOracle t).bind _ = (ProbComp.unifOracle t).bind _
      exact congrArg (PMF.bind _) (funext fun r => ih r i fit s good j)
    | inr q =>
      cases j with
      | zero => rfl
      | succ j =>
        change (service h N q s).bind _ = (O h q s).bind _
        rw [law h N q s (mono h (by omega) good)]
        apply Probability.PMF.bind_congr_on_support
        intro r hr
        exact ih r.1 (i+1) (by simp at fit;omega) r.2 (grow h q s i good r hr) j

theorem remaining {α} (h : ROM.Params) {P : Split.Prog Port Word α} {n : ℕ} (qb : P.IsQueryBounded n)
    (s : ROM.State) (j : ℕ) (q : Port) (st : ROM.State) (k : Word → Split.Prog Port Word α)
    (mem : Sum.inr (q,st,k) ∈ (pause (O h) P s j).support) :
    j+1≤n ∧ ∀ c, (k c).IsQueryBounded (n-(j+1)) := by
  induction qb generalizing s j with
  | pure a t => change Sum.inr (q,st,k) ∈ (PMF.pure (.inl (a,s)) : PMF (Cut Port ROM.State α)).support at mem; simp at mem
  | liftBind op next n bound ih =>
    cases op with
    | inl t =>
      obtain ⟨r,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp mem
      simpa using ih r s j hr
    | inr u =>
      cases j with
      | zero =>
        change Sum.inr (q,st,k) ∈ (PMF.pure (Sum.inr (u,s,next) : Cut Port ROM.State α)).support at mem
        simp only [PMF.mem_support_pure_iff,Sum.inr.injEq,Prod.mk.injEq] at mem
        obtain ⟨rfl,rfl,rfl⟩ := mem
        simpa using (show 1≤1+n ∧ ∀ c,(k c).IsQueryBounded n from ⟨by omega,bound⟩)
      | succ j =>
        obtain ⟨r,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp mem
        obtain ⟨hj,hk⟩ := ih r.1 r.2 j hr
        simp only [Sum.elim_inr]
        exact ⟨by omega,fun c => by convert hk c using 1 <;> omega⟩
end Foundations.FSLocalHash
