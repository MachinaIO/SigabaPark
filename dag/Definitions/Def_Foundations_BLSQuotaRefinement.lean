import Definitions.Def_Foundations_BLSQuotaMachine

/-! # Oracle law for the installed BLS signing and hash port -/
namespace Foundations.BLSQuotaRefinement
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSRecognition BLSQuotaPorts BLSQuotaMachine
open Cascade.PacketChain Cascade.PacketRoute BLSArithmetic
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
abbrev S := BLSSharedHost.State I I P

def quota (Q : ℕ) (history : List I) := List.replicate (Q-history.length) true
def encode (pk u v : Word) (Q : ℕ) (s : S (I:=I) P) :=
  state pk u v (quota Q s.1) (table P code s.2)

theorem fits_gate (B : ℕ) (q pk u v tok tab : Word) (h : (encodeTuple [q,state pk u v tok tab]).length≤B) :
    (admitted q pk u v tok tab).length≤(gate (openState B).bound).bound := by
  have ho := pure_fits _ _ _ ((openState_run _ _ _ h).trans (congrArg PMF.pure (append_tuple [q] [pk,u,v,tok,tab])))
  have hg := pure_fits _ _ _ (gate_run _ q pk u v tok tab ho)
  exact (field_len _ _ (by simp : admitted q pk u v tok tab ∈ [q,reject (state pk u v tok tab),admitted q pk u v tok tab])).trans hg

theorem token_step (Q : ℕ) (s : List I) (i : I) (h : s.length<Q) :
    (quota Q s).drop 1=quota Q (i::s) := by
  simp [quota,List.drop_replicate,Nat.sub_sub,Nat.add_comm]

theorem port_law (R : Message code) (Q t L N B : ℕ) (a b : Scalar P) (pk : Word)
    (o : Fin 2) (q : Word) (s : S (I:=I) P) (hq : q.length≤L) (hs : s.2.length≤N)
    (hist : ∀ x∈s.2,(code x.1).length≤L)
    (hb : (encodeTuple [q,encode P code pk (P.val.g1 a.val) (P.val.g1 b.val) Q s]).length≤B) :
    (handler P R (decide (o=1)) Q t L N B).M.run (encodeTuple [q,encode P code pk (P.val.g1 a.val) (P.val.g1 b.val) Q s]) =
      (BLSSharedHost.step P (BLSBoundedReduction.entries P Q t)
        (BLSOnlineReduction.handle P code Q (point P a.val) (point P b.val)) (o,q) s).map
        (fun z => encodeTuple [z.1,encode P code pk (P.val.g1 a.val) (P.val.g1 b.val) Q z.2]) := by
  classical
  rw [encode,BLSQuotaMachine.route _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb]
  by_cases hv : ∃ i,code i=q
  · obtain ⟨i,rfl⟩ := hv
    rw [if_pos ⟨i,rfl⟩,accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hs hist (fits_gate _ _ _ _ _ _ _ hb)]
    unfold BLSSharedHost.step BLSOnlineReduction.handle
    have dec : decodeBy code (code i)=some i := by
      unfold decodeBy
      split
      · rename_i h; congr 1; exact code.injective (Classical.choose_spec h)
      · rename_i h; exact (h ⟨i,rfl⟩).elim
    rw [dec]
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_comp,PMF.map_bind]
    rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    rintro ⟨e,st⟩ _
    by_cases hp : o=1 <;> by_cases h : s.1.length<Q
    all_goals simp [hp,h,ProbOracleComp.runWith_pure,allowed,remaining,encode,BLSTableReply.reply,
      Function.comp_def,quota,List.drop_replicate,Nat.sub_sub,Nat.add_comm,Nat.sub_eq_zero_iff_le, Nat.not_lt.mp]
  · rw [if_neg hv]
    simp [BLSSharedHost.step,BLSOnlineReduction.handle,decodeBy,hv,ProbOracleComp.runWith_pure,
      encode,reject]

end Foundations.BLSQuotaRefinement
