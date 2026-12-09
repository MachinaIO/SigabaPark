import Definitions.Def_Foundations_CurveOrder
import Definitions.Def_Foundations_LogFieldSolver

/-! # Costed random shifting of a certified elliptic-curve challenge -/
namespace Foundations.CurveShift
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires CurveAffine CurvePoint GlueP GGMHM
abbrev Word := List Bool
def cap (P : EC) (T : ℕ) := 16*(size P+T+2)
noncomputable def sample (P : EC) (T : ℕ) : Stage :=
  let N := cap P T
  let code := frmL 41 N [38,1]
  ⟨parseCM [1] T code N N,KM*(100*N+3*T+100)^2,by
    apply (cost_parseCM_le _ _ (lf_frmL ..) _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [code,pcount_frmL,N,cap];omega⟩
theorem sample_run (P : EC) (T : ℕ) (x : Word) (hl : x.length=size P) :
    (sample P T).M.run (encodeTuple [x])=(uniformWord T).map (fun s => encodeTuple [s,x]) := by
  rw [sample,run_parseCM [1] (by unfold Reserved;decide) _ _ (lf_frmL ..) (cf_frmL ..) _ _ [x] rfl
    (by simp [cap,hl];omega) (by simp [encodeTuple_cons,encodeTuple_nil,cap,hl];omega)]
  apply Probability.PMF.map_congr_on_support
  intro s hs
  have hlen := BitString.length_of_mem_support_uniformList hs
  rw [run_frmL 41 _ [38,1] _ (by decide) (by decide) (by simp [cap,ld,updApp,hl,hlen];omega)]
  simp [ld,updApp]

def shiftArg (P : EC) := tuple [.cat (.reg 0) (.literal [false]),.literal (P.encPoint P.gen),.reg 1]
noncomputable def shift (P : EC) (T : ℕ) :=
  ShamirRoot.seq (save [T,size P] (shiftArg P) (CurveScalar.machine P T))
    (route [size P,T,size P] (tuple [.reg 0,.reg 0,.reg 1]))
theorem elt_len (P : EC) (a : ℕ) : (P.elt a).length=size P := point_len _ _
theorem norm_base (P : EC) (h : P.Valid) (a : ℕ) : reduced P (P.smul a P.gen) := by
  haveI : Fact P.p.Prime := ⟨h.1⟩
  rw [CurveOrder.scalar_gen P h]
  cases v : a • CurveOrder.gen P h with
  | zero => trivial
  | some => exact ⟨ZMod.val_lt _,ZMod.val_lt _⟩
theorem shift_run (P : EC) (h : P.Valid) (T a : ℕ) (s : Word) (hs : s.length=T) :
    (shift P T).M.run (encodeTuple [s,P.elt a])=
      PMF.pure (encodeTuple [P.elt (a+val s),P.elt (a+val s),s]) := by
  have hpad : s++[false]=toBits (T+1) (val s) := RSATDF.InvModP.word_eq (by simp [hs]) (DHM.val_append_false _)
  have small : val s<2^(T+1) := (val_lt s).trans_le (by rw [hs];exact Nat.pow_le_pow_right (by decide) (by omega))
  have act := CurveScalar.run P h.2.1 h.2.2.2.1 T (val s) P.gen (P.smul a P.gen) small
    ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩ (norm_base P h a)
  rw [CurveOrder.shift P h T a _ small] at act
  have arg : eval id (encodeTuple [s,P.elt a]) [s,P.elt a] (shiftArg P) =
      encodeTuple (CurveRound.registers P T (val s) P.gen (P.smul a P.gen)) := by
    simp [eval_tuple,eval,shiftArg,CurveRound.registers,hpad,DLog.ECParams.elt]
  have saveStep := save_run [T,size P] (shiftArg P) (CurveScalar.machine P T) [s,P.elt a] (P.elt (a+val s))
    (by simp [hs,elt_len]) (arg ▸ act)
  rw [shift,followed _ _ _ _ saveStep,route_run _ _ _ (by simp [hs,elt_len]),eval_tuple]
  rfl
noncomputable def draw (P : EC) (T : ℕ) := ShamirRoot.seq (LogFieldSolver.box (size P))
  (ShamirRoot.seq (sample P T) (shift P T))
private theorem composeDraw (A B C : Stage) (x y : Word) (T : ℕ) (f g : Word → Word)
    (ha : A.M.run x=PMF.pure y) (hb : B.M.run y=(uniformWord T).map f)
    (hc : ∀ s,s.length=T → C.M.run (f s)=PMF.pure (g s)) :
    (ShamirRoot.seq A (ShamirRoot.seq B C)).M.run x=(uniformWord T).map g := by
  rw [followed _ _ _ _ ha,ShamirRoot.seq,Machine.run_andThenLin,hb,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro s hs
  exact hc s (BitString.length_of_mem_support_uniformList hs)
theorem draw_law (P : EC) (h : P.Valid) (T a : ℕ) :
    (draw P T).M.cost ≤ (draw P T).bound ∧
    (draw P T).M.run (P.elt a)=(uniformWord T).map (fun s => encodeTuple [P.elt (a+val s),P.elt (a+val s),s]) := by
  refine ⟨(draw P T).cost,?_⟩
  exact composeDraw (LogFieldSolver.box (size P)) (sample P T) (shift P T) (P.elt a) (encodeTuple [P.elt a]) T
    (fun s => encodeTuple [s,P.elt a]) _ (RevocationTree.Device.frame_run (size P) _ (elt_len P a).le)
    (sample_run _ _ _ (elt_len ..)) (shift_run _ h _ _)
end Foundations.CurveShift
