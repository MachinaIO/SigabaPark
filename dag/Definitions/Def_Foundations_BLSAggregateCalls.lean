import Definitions.Def_Foundations_BLSAggregateClient
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-! # Private table call budget for the adaptive aggregate client -/
namespace Foundations.BLSAggregateClient
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSSimulation BLSAggregateROM BLSAggregateOutput BLSAggregateAccepted
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)

theorem sample_calls (pop : Bool) (k : Key P) (i : I) : (sample P pop k i).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

theorem pop_calls (k : Key P) : (popSample (I:=I) P k).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

theorem hash_calls (pop : Bool) (pk : Key P) (v : BasePoint) (w : Word) :
    (hash P code pop pk v w).IsQueryBounded 2 := by
  unfold hash
  repeat' first | apply OracleComp.IsCostBounded.pure | split
  all_goals exact (sample_calls P _ _ _).bind fun _ => .pure _ 0

theorem port_calls (pop : Bool) (Q : ℕ) (pk : Key P) (u v : BasePoint)
    (q : Fin (if pop then 3 else 2) × Word) (s : List I) :
    (handler P code pop Q pk u v q s).IsQueryBounded 2 := by
  unfold handler
  repeat' first | apply OracleComp.IsCostBounded.pure | split
  all_goals first
    | exact (sample_calls P _ _ _).bind fun _ => .pure _ 0
    | exact (hash_calls P code _ _ _ _).bind fun _ => .pure _ 0
    | exact ((pop_calls P _).bind fun _ => .pure _ 0).mono (by decide : 1+0≤2)

theorem parsed_length (pop : Bool) (N : ℕ) (w sig : Word) (ss : List (Submitted P I))
    (h : parsed P code pop N w = some (ss,sig)) : ss.length ≤ N := by
  unfold parsed at h
  cases ha : decodeArgs 3 w with
  | none => simp [ha] at h
  | some args =>
    rcases args with _|⟨ks,_|⟨ms,_|⟨sg,_|⟨k,ks'⟩⟩⟩⟩ <;> simp [ha] at h
    cases hk : AggregateSignature.decodeVec ks <;> simp [hk] at h
    cases hm : AggregateSignature.decodeVec ms <;> simp [hm] at h
    rename_i kv mv
    obtain ⟨⟨_,cap⟩,h⟩ := h
    cases hd : mv.mapM (decodeBy code) <;> simp [hd] at h
    unfold rows at h
    cases hu : kv.mapM (unpackKey P pop) <;> simp [hu] at h
    obtain ⟨rfl,_⟩ := h
    simp only [List.length_map,List.length_zip]
    exact le_trans (Nat.min_le_left ..) ((map_length _ _ _ hu).le.trans cap)

theorem rows_calls (pop : Bool) (pk : Key P) (ss : List (Submitted P I)) :
    (ss.mapM (loadRow P pop pk)).IsQueryBounded (3*ss.length) := by
  induction ss with
  | nil => exact .pure _ _
  | cons s ss ih =>
    rw [List.mapM_cons, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    apply OracleComp.IsCostBounded.bind (n:=3)
    · exact (sample_calls P _ _ _).bind fun _ => (pop_calls P _).bind fun _ => .pure _ 0
    · intro x
      exact ih.bind fun _ => .pure _ 0

theorem calls (pop : Bool) (Q N : ℕ) (pk : Key P) (u v : BasePoint) (A : Machine (if pop then 3 else 2)) :
    (client P code pop Q N pk u v A).IsQueryBounded (1+(A.time*2+3*N)) := by
  unfold client
  apply OracleComp.IsCostBounded.bind (n:=1)
  · exact (pop_calls P _).bind fun _ => .pure _ 0
  · intro x
    apply OracleComp.IsCostBounded.bind (n:=A.time*2)
    · unfold play
      let cost := Sum.elim (fun _ : ℕ => 0) (fun _ : Fin (if pop then 3 else 2) × Word => 2)
      have hc := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time x).1
      apply OracleComp.IsCostBounded.run_interpret _ (hc.mul_of_le (cost':=cost) (c:=2) (by rintro (i|q) <;> simp [cost]))
      rintro (k|q) s
      · exact (ProbOracleComp.IsQueryBounded.sample _).bind (fun _ => .pure _ 0)
      · exact port_calls P code pop Q pk u v q s
    · intro o
      rcases o with ⟨w,s⟩
      change (last P code pop N pk w).IsQueryBounded (3*N)
      unfold last
      cases h : parsed P code pop N w with
      | none => exact .pure _ _
      | some pair =>
        rcases pair with ⟨ss,sig⟩
        exact (((rows_calls P pop pk ss).bind fun _ => .pure _ 0).mono
          (Nat.mul_le_mul_left 3 (parsed_length P code pop N w sig ss h)))

end Foundations.BLSAggregateClient
