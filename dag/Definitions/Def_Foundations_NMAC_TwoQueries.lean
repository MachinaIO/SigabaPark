import Definitions.Def_Foundations_NMAC_ReplyClock
import Definitions.Def_Foundations_InlineRelay


namespace Foundations.NMAC.PairPrefix
open SigabaNeo Cslib Turing MultiTapeMachine

def put (b : Bool) (s : Fin 8) : MultiTapeMachine.Action 0 Bool (Fin 8) (Fin 1) :=
  .step ⟨0, fun _ => (none,0), none, some s⟩ (fun _ => some b) (fun _ => 0)

def ptm : MultiTapePTM 0 Bool (Fin 8) (Fin 1) where
  initial := 0
  tr s _ _ _ _ := ![put true 1,put false 2,put false 3,.query 0 4,
    put true 5,put true 6,put false 7,.query 0 0] s

noncomputable def twoQ : Machine 1 := Machine.ofPTMOps ptm 8

private theorem decode_emb (xs : List (List Bool)) :
    decodeBy PrefixFreePRF.tupleEmb (encodeTuple xs) = some xs := by
  unfold decodeBy
  split
  · rename_i h
    exact congrArg some (PrefixFreePRF.tupleEmb.injective (Classical.choose_spec h))
  · rename_i h
    exact False.elim (h ⟨xs,rfl⟩)

theorem twoQ_table : mu2 0 0 1 1 0 twoQ = PMF.pure ([],entries) := by
  let O := VarPRF.vlOracle (pN 0 0 1 1 0) (fun _ => uniformWord 0)
  have o0 : O (0,encodeTuple [[false]]) [] = PMF.pure ([],[([[false]],[])]) := by
    simp [O,VarPRF.vlOracle,decode_emb,show uniformWord 0 = PMF.pure [] from BitString.uniformList_zero,
      PrefixFreePRF.IsInput,pN,nmacParams,pFn,prfP]
  have o1 : O (0,encodeTuple [[true]]) [([[false]],[])] = PMF.pure ([],entries) := by
    simp [O,VarPRF.vlOracle,decode_emb,show uniformWord 0 = PMF.pure [] from BitString.uniformList_zero,
      PrefixFreePRF.IsInput,pN,nmacParams,pFn,prfP,entries]
  unfold mu2 twoQ
  rw [Machine.runWith_ofPTMOps, MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map]
  rw [law_succ_det ptm O 7 _ _ rfl (q := 0) (action := ⟨0,fun _ => (none,0),none,some 1⟩)
    (symbol := fun _ => some true) (move := fun _ => 0) (fun _ => rfl)]
  rw [law_succ_det ptm O 6 _ _ rfl (q := 1) (action := ⟨0,fun _ => (none,0),none,some 2⟩)
    (symbol := fun _ => some false) (move := fun _ => 0) (fun _ => rfl)]
  rw [law_succ_det ptm O 5 _ _ rfl (q := 2) (action := ⟨0,fun _ => (none,0),none,some 3⟩)
    (symbol := fun _ => some false) (move := fun _ => 0) (fun _ => rfl)]
  rw [Relay.law_succ_query ptm O 4 _ _ rfl (q := 3) (o := 0) (nx := 4) (fun _ => rfl)]
  conv_lhs => enter [2,1]; change O (0,encodeTuple [[false]]) []
  rw [o0,PMF.pure_bind]
  rw [law_succ_det ptm O 3 _ _ rfl (q := 4) (action := ⟨0,fun _ => (none,0),none,some 5⟩)
    (symbol := fun _ => some true) (move := fun _ => 0) (fun _ => rfl)]
  rw [law_succ_det ptm O 2 _ _ rfl (q := 5) (action := ⟨0,fun _ => (none,0),none,some 6⟩)
    (symbol := fun _ => some true) (move := fun _ => 0) (fun _ => rfl)]
  rw [law_succ_det ptm O 1 _ _ rfl (q := 6) (action := ⟨0,fun _ => (none,0),none,some 7⟩)
    (symbol := fun _ => some false) (move := fun _ => 0) (fun _ => rfl)]
  rw [Relay.law_succ_query ptm O 0 _ _ rfl (q := 7) (o := 0) (nx := 0) (fun _ => rfl)]
  conv_lhs => enter [2,1]; change O (0,encodeTuple [[true]]) [([[false]],[])]
  rw [o1,PMF.pure_bind]
  change PMF.map _ (ProbOracleComp.runWith O (pure _) entries) = _
  rw [ProbOracleComp.runWith_pure,PMF.pure_map]
  rfl

theorem no_red2 (B : Machine 1) : ¬ Red2Law 0 0 1 1 0 (Nat.log 2 twoQ.time + 1) twoQ B := by
  intro h
  let t := Nat.log 2 twoQ.time + 1
  let g := fun d xs => PMF.pure (replies B.time d xs)
  have same : colLaw 0 0 1 1 0 t twoQ (g false) = colLaw 0 0 1 1 0 t twoQ (g true) :=
    ((h _).symm.trans (pf_replies_eq _ B _)).trans (h _)
  unfold colLaw at same
  rw [twoQ_table,PMF.pure_bind,PMF.pure_bind] at same
  have leftMem : [true] ∈ ((NumberKit.expSampler (2^t) t).bind fun i =>
      (NumberKit.expSampler (2^t) t).bind fun j => pairOut 1 (g false) entries i j).support := by
    have hs (i : ℕ) (hi : i < 2^t) : i ∈ (NumberKit.expSampler (2^t) t).support := by
      rw [NumberKit.expSampler,PMF.support_map]
      exact ⟨⟨i,hi⟩, Probability.PMF.mem_support_uniformOfFintype _, Nat.mod_eq_of_lt hi⟩
    refine (PMF.mem_support_bind_iff ..).mpr ⟨0,hs 0 (by positivity),?_⟩
    refine (PMF.mem_support_bind_iff ..).mpr ⟨1,hs 1 (by dsimp [t]; exact Nat.one_lt_pow (by omega) (by decide)),?_⟩
    rw [show pairOut 1 (g false) entries 0 1 = _ from compare B.time false]
    simp
  rw [same] at leftMem
  obtain ⟨i,_,hi⟩ := (PMF.mem_support_bind_iff ..).mp leftMem
  obtain ⟨j,_,hj⟩ := (PMF.mem_support_bind_iff ..).mp hi
  change [true] ∈ (pairOut 1 (g true) entries i j).support at hj
  by_cases ok : i < j ∧ j < entries.length
  · have hn : entries.length = 2 := rfl
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    rw [show pairOut 1 (g true) entries 0 1 = _ from compare B.time true] at hj
    simp at hj
  · simp [pairOut,ok] at hj

end Foundations.NMAC.PairPrefix
