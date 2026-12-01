import Definitions.Def_Foundations_FDHDynamicSlot
import Definitions.Def_Foundations_Impl_HashSign

/-! # Removing final verification from the dynamic TDF inverter
A successful programmed verification implies that the signature already on
the adversary's output tape is a preimage. This includes a message whose
first public hash query is the verifier's final query. -/
namespace Foundations.FDHDynamicExtraction
open SigabaNeo Cslib ROM FDHROM FDHAdaptiveGuess FDHAdaptivePivot FDHTargetEmbedding
open FDHDynamicSlot FDHAdaptiveVerification FDHAdaptiveCacheView FDHAdaptiveSlot
def Good (t : Store) := ∀ m,t.1=.planted m → t.2.table.lookup m=none

theorem offCache (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (q : Fin 2 × Word)
    (s : State) (m : Word) (ne : q.2≠m) (r : Word × State) (hr : r∈(simulated h allow f q s).support) :
    r.2.table.lookup m=s.table.lookup m := by
  rw [←drawLaw] at hr
  obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  cases eq : s.table.lookup q.2 <;> simp [draw,supply,eq,record,program,List.lookup,beq_eq_false_iff_ne.mpr ne,
    beq_eq_false_iff_ne.mpr ne.symm] <;> split_ifs <;> simp_all [record,program,List.lookup,beq_eq_false_iff_ne.mpr ne,
      beq_eq_false_iff_ne.mpr ne.symm]

theorem keep (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word)
    (q : Fin 2 × Word) (s : Store) (ok : Good s) (r : Word × Store)
    (hr : r∈(FDHDynamicSlot.host h allow f y q s).support) : Good r.2 := by
  obtain ⟨p,t⟩ := s
  cases p with
  | failed => simp [FDHDynamicSlot.host] at hr;subst r;exact ok
  | waiting j =>
    cases j with
    | succ j =>
      obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      simp [Good,tag]
    | zero =>
      simp only [FDHDynamicSlot.host] at hr
      split at hr
      next usable =>
        rw [PMF.mem_support_pure_iff] at hr;subst r
        simpa [Good,record] using usable.2.2
      next => rw [PMF.mem_support_pure_iff] at hr;subst r;simp [Good]
  | planted m =>
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    have fresh := ok m rfl
    intro w eq
    change Phase.planted m=Phase.planted w at eq
    cases eq
    change z.2.table.lookup m=none
    unfold handler at hz
    split at hz
    · split at hz
      · rw [PMF.mem_support_pure_iff] at hz;simpa [hz,record] using fresh
      · split at hz <;> rw [PMF.mem_support_pure_iff] at hz <;> simpa [hz,record] using fresh
    · exact (offCache h allow f q t m (by assumption) z hz).trans fresh

theorem readHit (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y m : Word)
    (s : Store) (ok : Good s) (r : Word × Store)
    (hr : r∈(FDHDynamicSlot.host h allow f y (1,m) s).support) (marked : r.2.1=.planted m) : r.1=y := by
  obtain ⟨p,t⟩ := s
  cases p with
  | waiting j =>
    cases j with
    | zero => simp only [FDHDynamicSlot.host] at hr; split at hr <;> rw [PMF.mem_support_pure_iff] at hr <;> simp_all
    | succ j => obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr; cases marked
  | failed => simp [FDHDynamicSlot.host] at hr;subst r;cases marked
  | planted w =>
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    change Phase.planted w=Phase.planted m at marked
    cases marked
    have fresh := ok m rfl
    simp [handler,isPublic,fresh] at hz
    simp [hz,tag]

noncomputable def candidate (out : Word) : Word := match decodeArgs 2 out with
  | some [_,sg] => sg
  | _ => []

theorem output (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y out : Word)
    (s : Store) (ok : Good s) (z : Result × Store)
    (hz : z∈(ProbOracleComp.runWith (FDHDynamicSlot.host h allow f y) (finish h allow f out) s).support)
    (win : score accepted z=true) : f (candidate out)=y := by
  unfold finish at hz
  split at hz
  next m sg eq =>
    split at hz
    · simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.mem_support_bind_iff] at hz
      obtain ⟨r,hr,hz⟩ := hz
      simp [ProbOracleComp.runWith_pure] at hz;subst z
      cases hp : r.2.1 with
      | failed => simp [score,hp] at win
      | waiting j => simp [score,hp] at win
      | planted w =>
        simp [score,hp,unsignedScore,accepted] at win
        obtain ⟨⟨rfl,yes⟩,_⟩ := win
        simpa [candidate,eq] using yes.trans (readHit h allow f y w s ok r hr hp)
    · simp [ProbOracleComp.runWith_pure] at hz;subst z
      cases hp : s.1 <;> simp [score,hp,unsignedScore,accepted] at win
  next =>
    simp [ProbOracleComp.runWith_pure] at hz;subst z
    cases hp : s.1 <;> simp [score,hp,unsignedScore,accepted] at win
end Foundations.FDHDynamicExtraction
