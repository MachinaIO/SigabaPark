import Definitions.Def_Foundations_SigmaSharesCost
import Definitions.Def_Foundations_GQExtractCost

/-! # Extractor dispatch for an XOR-share OR composition
A branch prefix contains its statement, common commitment and two replies.
Both selected branch challenges are appended by the machine. Branch
extractors may prefix their returned witness with their branch identifier. -/
namespace Foundations.SigmaOrFork
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing SigmaShares
open GQTape ShamirRoot RSAHashStages RSAHashWires
def packet (x d e : Wd) := x ++ MultiTapeTM.frame d ++ MultiTapeTM.frame e
def pkt (x d e : ℕ) := Expr.cat (args x d) (.framed (.reg e))
def xp (c d : ℕ) := tuple [.literal [],.reg c,.reg d]
noncomputable def equal (h : ℕ) := seq (compareWords h) (route [1] (.reg 0))
theorem eq_run (h : ℕ) (d e : Wd) (hd : d.length=h) (he : e.length=h) :
    (equal h).M.run (encodeTuple [d,e])=PMF.pure [decide (d=e)] := by
  rw [equal,followed _ _ _ _ (compare_run h d e hd.le he.le)]
  simpa [eval] using route_run [1] (.reg 0) [[decide (d=e)]] (by simp)

noncomputable def select (u v h : ℕ) (M N : Machine) :=
  let ks := [1,h,h,u,v,h,h,h,h]
  branch (bytes ks) (seq (route ks (pkt 4 2 1)) (SigmaParallel.stage N))
    (seq (route ks (pkt 3 6 8)) (SigmaParallel.stage M))
noncomputable def fork (u v h : ℕ) (M N : Machine) :=
  seq (save [u,v,h,h,h,h] (xp 2 3) (xorStage h))
  (seq (save [h,u,v,h,h,h,h] (xp 5 6) (xorStage h))
  (seq (save [h,h,u,v,h,h,h,h] (tuple [.reg 5,.reg 7]) (equal h)) (select u v h M N)))

theorem run_fork (u v h : ℕ) (M N : Machine) (x y c d e f : Wd)
    (hx : x.length=u) (hy : y.length=v) (hc : c.length=h) (hd : d.length=h)
    (he : e.length=h) (hf : f.length=h) :
    (fork u v h M N).M.run (encodeTuple [x,y,c,d,e,f]) =
      if d=f then N.run (packet y (OTP.xorWord c d) (OTP.xorWord e f)) else M.run (packet x d f) := by
  let a := OTP.xorWord c d
  let b := OTP.xorWord e f
  have ha : a.length=h := by simp [a,hc]
  have hb : b.length=h := by simp [b,he]
  have X := save_run [u,v,h,h,h,h] (xp 2 3) (xorStage h) [x,y,c,d,e,f] a (by simp [*])
    (by simpa [xp,eval,a] using xor_run h c d hc hd)
  have Y := save_run [h,u,v,h,h,h,h] (xp 5 6) (xorStage h) [a,x,y,c,d,e,f] b (by simp [*])
    (by simpa [xp,eval,b] using xor_run h e f he hf)
  let B := decide (d=f)
  let ws := [[B],b,a,x,y,c,d,e,f]
  let ks := [1,h,h,u,v,h,h,h,h]
  have H : ws.map List.length=ks := by simp [ws,ks, *]
  have E := save_run [h,h,u,v,h,h,h,h] (tuple [.reg 5,.reg 7]) (equal h) [b,a,x,y,c,d,e,f] [B]
    (by simp [*]) (by simpa [B,eval] using eq_run h d f hd hf)
  have len := enc_len ws
  rw [H] at len
  rw [fork,followed _ _ _ _ X,followed _ _ _ _ Y,followed _ _ _ _ E,select,branch_run _ _ _ _ len]
  change (if B then _ else _ : Stage).M.run (encodeTuple ws) = _
  by_cases hdf : d=f
  · rw [if_pos (by simpa [B] using hdf),if_pos hdf,followed _ _ _ _ (route_run ks (pkt 4 2 1) ws H)]
    rfl
  · rw [if_neg (by simpa [B] using hdf),if_neg hdf,followed _ _ _ _ (route_run ks (pkt 3 6 8) ws H)]
    rfl

theorem separated (c d e f : Wd) (diff : c≠e) :
    if d=f then OTP.xorWord c d ≠ OTP.xorWord e f else d≠f := by
  split
  next eq =>
    subst f
    intro h
    exact diff (by simpa only [OTP.xorWord_xorWord_right] using congrArg (fun w => OTP.xorWord w d) h)
  next h => exact h
open GQCost MerkleBounds SigmaSharesCost

theorem uniform : ∃ K d : ℕ, ∀ i : Inputs,
    (fork i.u i.v i.h i.M i.N).M.cost ≤ K*(SigmaSharesCost.size i+1)^d := by
  obtain ⟨hu,hv,hh,_,_,_,_,hm,hn⟩ := SigmaSharesCost.coord
  have eqP : SigmaSharesCost.P (fun i => (equal i.h).bound) := by
    apply sqStage (cmp_bound hh) (rt _ _ ?_ ?_)
    all_goals simp only [bytes,width,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,List.getElem?_cons_zero,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have stages : SigmaSharesCost.P (fun i => (fork i.u i.v i.h i.M i.N).bound) := by
    unfold fork select
    apply sqStage (sv _ _ _ ?_ ?_ xorP) (sqStage (sv _ _ _ ?_ ?_ xorP) (sqStage (sv _ _ _ ?_ ?_ eqP)
      (GQExtractCost.branchP ?_ (sqStage (rt _ _ ?_ ?_) hn) (sqStage (rt _ _ ?_ ?_) hm))))
    all_goals simp only [bytes,width,tuple,xp,pkt,args,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  exact stages.of_le (fun i => Stage.cost _)
end Foundations.SigmaOrFork
