import Definitions.Def_Foundations_FSNativeSnapshot
import Definitions.Def_Foundations_FSSessionReplyTape
import Definitions.Def_Foundations_FSCacheTape
import Definitions.Def_Foundations_CPACipher

/-! # Native saved-state one-session Fiat–Shamir reduction
The first phase runs the adversary to a uniformly chosen position and retains
its physical configuration. The second phase installs the verifier's challenge
with the deterministic cache tape, uses the reply and table produced by that
tape for resumption, and runs the explicit response tape on the completed
candidate. Its success is measured in the stable ROM soundness experiment. -/
namespace Foundations.FSNativeSession
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMSound FSHistorySound FSSavedRun
open scoped ENNReal

noncomputable def finish (out : Word) : Split.Prog Port Word Candidate :=
  match candidate out with
  | none => pure none
  | some (y,t,z) => (fun c => some (y,t,z,c)) <$> ProbOracleComp.query (0,encodeTuple [y,t])

theorem wire_inj : Function.Injective FSCacheTape.wire := by
  have one : Function.Injective (fun e : Word × Word => GGM.encE (e.1,false,e.2)) := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    simpa [GGM.encE] using encodeTuple_injective h
  intro u v eq
  have h := encodeTuple_injective eq
  simp only [FSCacheTape.tagged,List.map_map,Function.comp_def] at h
  exact List.map_injective_iff.mpr one h

noncomputable def unpack (s : ROM.State) (q : Port) (w : Word) : Word × ROM.State :=
  let fields := decodeTuple 2 w
  let tbl := (decodeBy ⟨FSCacheTape.wire,wire_inj⟩ (fields.getD 1 [])).getD []
  (fields.getD 0 [],{record true s q.2 with table:=tbl})

theorem unpack_eq (s : ROM.State) (q : Port) (c : Word) :
    unpack s q (encodeTuple [c,FSCacheTape.wire ((q.2,c)::s.table)])=(c,install q s c) := by
  unfold unpack
  rw [show 2=[c,FSCacheTape.wire ((q.2,c)::s.table)].length from rfl,decodeTuple_encodeTuple]
  simp only [List.getD_cons_zero,List.getD_cons_succ]
  let en : Table ↪ Word := ⟨FSCacheTape.wire,wire_inj⟩
  have eq : decodeBy en (en ((q.2,c)::s.table))=some ((q.2,c)::s.table) := by simp [decodeBy]
  change (_, {record true s q.2 with table:=(decodeBy en (en ((q.2,c)::s.table))).getD []})=_
  rw [eq];rfl

def untag : Word → Option Word
  | true::z => some z
  | _ => none

noncomputable def answer (h : ROM.Params) (cut : FSOneSession.Saved) (c : Word) : PMF (Option Word) :=
  match cut with
  | .inl _ => PMF.pure none
  | .inr (q,s,k) => if fresh h q s then
      let n := q.2.length+c.length+(FSCacheTape.wire s.table).length
      ((FSCacheTape.given s.table.length n).run (encodeTuple [q.2,FSCacheTape.wire s.table,c])).bind fun w =>
        let (d,s') := unpack s q w
        (ProbOracleComp.runWith (O h) (k d) s').bind fun r =>
          let words := FSSessionReplyTape.fields q.2 c r.1
          ((FSSessionReplyTape.machine (words.map List.length).sum).run (encodeTuple words)).map untag
    else PMF.pure none

theorem answer_eq (h : ROM.Params) (cut : FSOneSession.Saved) (c : Word) :
    answer h cut c=FSSavedRows.cont (O h) (fresh h) install FSOneSession.response cut c := by
  rcases cut with _ | ⟨q,s,k⟩
  · rfl
  · simp only [answer,FSSavedRows.cont]
    split
    · rename_i hf
      have hmiss : s.table.lookup q.2=none := by
        simp only [fresh,Bool.and_eq_true,Option.isNone_iff_eq_none] at hf; exact hf.2
      rw [FSCacheTape.install_law _ _ _ _ _ hmiss le_rfl (by omega) (by omega) (by omega),PMF.pure_bind,unpack_eq]
      rw [← PMF.bind_pure_comp]
      apply congrArg (PMF.bind _)
      funext r
      rw [FSSessionReplyTape.law _ q c s r.2 r.1 (by
        intro w hw; exact List.le_sum_of_mem (List.mem_map_of_mem (f:=List.length) hw)),PMF.pure_map]
      change PMF.pure (untag (FSSessionReplyTape.result (FSOneSession.response q s c r))) = PMF.pure (FSOneSession.response q s c r)
      cases FSOneSession.response q s c r <;> rfl
    · rfl

noncomputable def game (h : ROM.Params) (p : SigmaProtocol.Params) (A : Machine 1) (x : Word) (k : ℕ) :=
  (Probability.PMF.uniformOfFintype (Fin (2^k))).bind fun i =>
    (FSNativeSnapshot.save A.machine (O h) finish A.time (A.machine.initialConfig x) empty i.val).bind fun n =>
      let cut := FSNativeSnapshot.decode A.machine finish n
      (FSMultiReplay.row p.chalLen (answer h cut)).map (cut,·)

theorem game_eq (h : ROM.Params) (p : SigmaProtocol.Params) (A : Machine 1) (x : Word) (k : ℕ) :
    game h p A x k=FSOneSession.verifierSession h p A x k := by
  unfold game FSOneSession.verifierSession FSOneSession.start
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext i
  rw [show pause (O h) (client A x) empty i.val =
      (FSNativeSnapshot.save A.machine (O h) finish A.time (A.machine.initialConfig x) empty i.val).map
        (FSNativeSnapshot.decode A.machine finish) from (FSNativeSnapshot.initial A _ finish x empty i.val).symm,
    PMF.bind_map]
  congr 1;funext n
  dsimp only [Function.comp_apply]
  congr 2
  exact funext (answer_eq h _)

theorem stable (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (params : NIProof.Params) (J : ROMNIProof.Implementation)
    (law : FiatShamirROMVerifierLaw.Law h R p I params J) (len : h.outLen=p.chalLen) (A : Machine 1) :
    let k := Nat.clog 2 (A.time+1)
    (ROMNIProof.experiment h R params J A).toOuterMeasure
      {r | r.2=[true] ∧ ∃ a : R.Y, r.1=some (R.encY a) ∧ ¬R.InL a} ≤
      (2^k : ℕ)*(game h p A (NIProof.paramsWord R params) k).toOuterMeasure (FSOneSession.Wins R p I) := by
  dsimp only
  rw [game_eq]
  exact FSOneSession.stable h R p I params J law len A
end Foundations.FSNativeSession
