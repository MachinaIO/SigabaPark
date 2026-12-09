import Definitions.Def_Foundations_BLSAggregateRowParse
/-! # Raw vector witnesses retained by the aggregate output parser -/
namespace Foundations.BLSAggregateParsedRows
open SigabaNeo Cslib ROM Pairing BLSAggregateClient BLSAggregateAccepted BLSAggregateOutput
abbrev W := List Bool
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ W)
structure Raw (P : Certified.Params) (I : Type) where
  kw : W
  mw : W
  row : Submitted P I
def Good (pop : Bool) (r : Raw P I) :=
  BLSAggregateRowParse.output P code pop r.kw r.mw = encodeTuple [r.row.1.1.val,r.row.2,code r.row.1.2]
theorem vec (w : W) (xs : List W) (h : AggregateSignature.decodeVec w=some xs) : encodeTuple xs=w := by
  unfold AggregateSignature.decodeVec at h
  split at h
  next e => cases h;exact Classical.choose_spec e
  next => contradiction
theorem assemble (pop : Bool) (ks ms : List W) (keys : List (BLSAggregateROM.Key P × W)) (msgs : List I)
    (hl : ks.length=ms.length) (hk : ks.mapM (unpackKey P pop)=some keys) (hm : ms.mapM (decodeBy code)=some msgs) :
    ∃ rs : List (Raw P I),rs.map Raw.kw=ks ∧ rs.map Raw.mw=ms ∧
      rs.map Raw.row=(keys.zip msgs).map (fun ((k,p),m) => ((k,m),p)) ∧ ∀ r∈rs,Good P code pop r := by
  induction ks generalizing ms keys msgs with
  | nil =>
    have he : ms=[] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst ms
    simp at hk hm
    subst keys;subst msgs
    exact ⟨[],rfl,rfl,rfl,by simp⟩
  | cons k ks ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      cases hx : unpackKey P pop k with
      | none => simp [List.mapM_cons,hx] at hk
      | some x =>
        cases hy : decodeBy code m with
        | none => simp [List.mapM_cons,hy] at hm
        | some y =>
          cases hx' : ks.mapM (unpackKey P pop) <;> simp [List.mapM_cons,hx,hx'] at hk
          cases hy' : ms.mapM (decodeBy code) <;> simp [List.mapM_cons,hy,hy'] at hm
          subst keys;subst msgs
          obtain ⟨rs,hks,hms,hr,hg⟩ := ih ms _ _ (by simpa using hl) hx' hy'
          let a : Raw P I := ⟨k,m,((x.1,y),x.2)⟩
          refine ⟨a::rs,by simp [a,hks],by simp [a,hms],by simp [a,hr],?_⟩
          intro r h
          rcases List.mem_cons.mp h with rfl|h
          · simp [a,Good,BLSAggregateRowParse.output,hx,hy]
          · exact hg r h

theorem accepted (pop : Bool) (N : ℕ) (w sig : W) (ss : List (Submitted P I))
    (h : parsed P code pop N w=some (ss,sig)) :
    ∃ rs : List (Raw P I),w=encodeTuple [encodeTuple (rs.map Raw.kw),encodeTuple (rs.map Raw.mw),sig] ∧
      rs.map Raw.row=ss ∧ rs.length≤N ∧ ∀ r∈rs,Good P code pop r := by
  unfold parsed at h
  cases hd : decodeArgs 3 w with
  | none => simp [hd] at h
  | some as =>
    rcases as with _|⟨k,_|⟨m,_|⟨s,_|⟨a,as⟩⟩⟩⟩ <;> simp [hd] at h
    cases hk : AggregateSignature.decodeVec k <;> simp only [hk,Option.bind_some,Option.bind_none,reduceCtorEq] at h
    cases hm : AggregateSignature.decodeVec m <;> simp only [hm,Option.bind_some,Option.bind_none,reduceCtorEq] at h
    rename_i ks ms
    split at h
    next => contradiction
    next ok =>
      cases hj : ms.mapM (decodeBy code) <;> simp only [hj,Option.bind_some,Option.bind_none,reduceCtorEq] at h
      rename_i msgs
      simp only [rows] at h
      cases hp : ks.mapM (unpackKey P pop) <;> simp [hp] at h
      obtain ⟨hss,rfl⟩ := h
      obtain ⟨rs,rk,rm,row,good⟩ := assemble P code pop ks ms _ msgs (by omega) hp hj
      refine ⟨rs,?_,row.trans hss,?_,good⟩
      · rw [rk,rm,vec k _ hk,vec m _ hm]
        exact (EtM.decodeArgs_some hd).2.symm
      · have l := congrArg List.length rk
        simp only [List.length_map] at l
        omega
end Foundations.BLSAggregateParsedRows
