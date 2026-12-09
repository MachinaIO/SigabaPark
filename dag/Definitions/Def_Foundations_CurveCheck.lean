import Definitions.Def_Foundations_CurveUndo

/-! # Checking the shifted discrete logarithm and releasing only the corrected answer -/
namespace Foundations.CurveCheck
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot CurveAffine CurvePoint CurveCase CurveAnswer CurveUndo
def trialArg (P : EC) := tuple [.reg 0,.literal (P.encPoint P.gen),.literal (P.encPoint none)]
noncomputable def checkPoint (P : EC) (T : ℕ) :=
  ShamirRoot.seq (save (ks P T) (trialArg P) (CurveScalar.machine P P.q.log2))
    (ShamirRoot.seq (route (size P::ks P T) (tuple [.reg 0,.reg 2])) (eqStage (size P)))
noncomputable def below (P : EC) (T : ℕ) :=
  ShamirRoot.seq (route (ks P T) (.cat (.reg 0) (.literal (toBits (CurveAnswer.width P.q) P.q))))
    (RSAHashUnitBranch.diff true (CurveAnswer.width P.q))
noncomputable def post (P : EC) (T : ℕ) :=
  let k := ks P T
  let fail := route k (.literal [])
  chooseBranch k (below P T) (chooseBranch k (checkPoint P T) (undo P T) fail) fail

def input (P : EC) (n b : ℕ) (s : Word) := [toBits (CurveAnswer.width P.q) n,P.elt b,s]
theorem lens (P : EC) (T n b : ℕ) (s : Word) (hs : s.length=T) :
    (input P n b s).map List.length=ks P T := by simp [input,ks,CurveShift.elt_len,hs]

theorem below_run (P : EC) (T n b : ℕ) (s : Word) (hs : s.length=T) (hn : n<2^(CurveAnswer.width P.q)) :
    (below P T).M.run (encodeTuple (input P n b s))=PMF.pure [decide (n<P.q)] := by
  have arg : (route (ks P T) (.cat (.reg 0) (.literal (toBits (CurveAnswer.width P.q) P.q)))).M.run
      (encodeTuple (input P n b s))=PMF.pure (toBits (CurveAnswer.width P.q) n ++ toBits (CurveAnswer.width P.q) P.q) :=
    (route_run _ _ _ (lens _ _ _ _ _ hs)).trans (by simp [input,eval])
  exact (followed _ _ _ _ arg).trans (by simpa [RSAHashUnitBranch.diff] using RSAHashDifference.run_machine true (CurveAnswer.width P.q) n P.q (Nat.zero_lt_succ _) hn Nat.lt_log2_self (by simp))

theorem check_run (P : EC) (h : P.Valid) (T n b : ℕ) (s : Word) (hs : s.length=T) (hn : n<2^(CurveAnswer.width P.q)) :
    (checkPoint P T).M.run (encodeTuple (input P n b s))=PMF.pure [decide (P.elt n=P.elt b)] := by
  have calc' := (CurveScalar.performance P h P.q.log2 n P.gen hn ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩).2
  have trial : (CurveScalar.machine P P.q.log2).M.run (eval id (encodeTuple (input P n b s)) (input P n b s)
      (trialArg P))=PMF.pure (P.elt n) := by
    simpa [trialArg,eval_tuple,eval,input,CurveRound.registers,DLog.ECParams.elt,CurveAnswer.width] using calc'
  have l := lens P T n b s hs
  have savePt := save_run _ _ _ _ _ l trial
  have l' : (P.elt n::input P n b s).map List.length=size P::ks P T := by simp [l,CurveShift.elt_len]
  have args : (route (size P::ks P T) (tuple [.reg 0,.reg 2])).M.run (encodeTuple (P.elt n::input P n b s))=
      PMF.pure (encodeTuple [P.elt n,P.elt b]) := (route_run _ _ _ l').trans (by simp [eval_tuple,eval,input])
  exact (followed _ _ _ _ savePt).trans ((followed _ _ _ _ args).trans
    (CurveAnswer.compare (size P) _ _ (CurveShift.elt_len ..) (CurveShift.elt_len ..)))

theorem post_run (P : EC) (h : P.Valid) [NeZero P.q] (T a n : ℕ) (s : Word) (hs : s.length=T)
    (hn : n<2^(CurveAnswer.width P.q)) :
    (post P T).M.run (encodeTuple (input P n (a+val s) s)) =
      PMF.pure (if n=(a+val s)%P.q then toBits (CurveAnswer.width P.q) (a%P.q) else []) := by
  let b := a+val s
  let k := ks P T
  let ws := input P n b s
  let fail := route k (.literal [])
  have l := lens P T n b s hs
  have hf : fail.M.run (encodeTuple ws)=PMF.pure [] := (route_run _ _ _ l).trans (by rfl)
  have pos := h.2.2.2.2.2.2.2.2.1.one_lt
  change (post P T).M.run (encodeTuple (input P n b s))=PMF.pure (if n=b%P.q then toBits (CurveAnswer.width P.q) (a%P.q) else [])
  rw [post,run_branch _ _ _ _ _ l _ (below_run _ _ _ _ _ hs hn)]
  by_cases nc : n<P.q
  · simp only [nc,decide_true,ite_true]
    rw [run_branch _ _ _ _ _ l _ (check_run P h T n b s hs hn)]
    have test : P.elt n=P.elt b ↔ n=b%P.q := by rw [CurveOrder.encoded_eq P h,Nat.mod_eq_of_lt nc]
    by_cases he : n=b%P.q
    · have actual := undo_run P pos T n (P.elt b) s (CurveShift.elt_len ..) hs nc
      have scalar : ((n:ZMod P.q)-(val s : ZMod P.q)).val=a%P.q := by
        rw [he,ZMod.natCast_mod];simp [b,Nat.cast_add,ZMod.val_natCast]
      rw [scalar] at actual
      rw [if_pos (decide_eq_true (test.mpr he)),if_pos he];exact actual
    · rw [if_neg (by simpa only [decide_eq_true_eq,test] using he),if_neg he];exact hf
  · have ne : n≠b%P.q := by have := Nat.mod_lt b (by omega : 0<P.q);omega
    simpa only [nc,decide_false,Bool.false_eq_true,ite_false,ne] using hf
end Foundations.CurveCheck
