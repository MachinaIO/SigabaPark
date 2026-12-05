import Definitions.Def_Foundations_CurveField
import Definitions.Def_Foundations_Impl_RSAHashSort

namespace Foundations.CurveCase
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot CurveField
noncomputable def strip (ks : List ℕ) := route (1::ks) (.drop 3 .input)
noncomputable def chooseBranch (ks : List ℕ) (pred yes no : Stage) :=
  ShamirRoot.seq (save ks .input pred) (branch (bytes (1::ks))
    (ShamirRoot.seq (strip ks) yes) (ShamirRoot.seq (strip ks) no))

theorem run_branch (ks : List ℕ) (pred yes no : Stage) (ws : List (List Bool)) (h : ws.map List.length=ks)
    (b : Bool) (hb : pred.M.run (encodeTuple ws)=PMF.pure [b]) :
    (chooseBranch ks pred yes no).M.run (encodeTuple ws) = (if b then yes else no).M.run (encodeTuple ws) := by
  have l : ([b]::ws).map List.length=1::ks := by simp [h]
  have hs : (strip ks).M.run (encodeTuple ([b]::ws))=PMF.pure (encodeTuple ws) := by
    rw [strip,route_run _ _ _ l];rfl
  rw [chooseBranch,followed _ _ _ _ (save_run ks .input pred ws [b] h hb),
    branch_run _ _ _ _ (by rw [enc_len,l]),RSAHashSort.bit_tuple]
  cases b <;> exact followed _ _ _ _ hs

noncomputable def less (p n : ℕ) (a b : Arg) :=
  ShamirRoot.seq (route (sizes p n) (.cat (a.expr p) (b.expr p))) (RSAHashUnitBranch.diff true (W p))

theorem run_less (p : ℕ) (hp : 1<p) (xs : List ℕ) (hs : ∀ x∈xs,x<p) (a b : Arg)
    (ha : a.OK xs.length) (hb : b.OK xs.length) :
    (less p xs.length a b).M.run (encodeTuple (fields p xs)) = PMF.pure [decide (a.get p xs<b.get p xs)] := by
  have pw : p<2^(W p) := (Nat.lt_size_self p).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  rw [less,followed _ _ _ _ (route_run _ _ _ (lens p xs))]
  simp only [eval,Arg.read p xs a ha,Arg.read p xs b hb]
  simpa [RSAHashUnitBranch.diff,AdditivePad.word] using RSAHashDifference.run_machine true (W p) (a.get p xs) (b.get p xs)
    (Nat.zero_lt_succ _) ((a.lt p (by omega) xs hs).trans pw) ((b.lt p (by omega) xs hs).trans pw) (by simp)

noncomputable def vertical (p : ℕ) :=
  ShamirRoot.seq (save (sizes p 4) ((Op.plus).arg p (.reg 1) (.reg 3)) (Op.plus.stage p))
    (less p 5 (.r 0) (.c 1))
theorem run_vertical (p : ℕ) (hp : 1<p) (x y v z : ℕ) (hx : x<p) (hy : y<p) (hv : v<p) (hz : z<p) :
    (vertical p).M.run (encodeTuple (fields p [x,y,v,z]))=PMF.pure [decide ((y+z)%p=0)] := by
  have hs : ∀ t∈[x,y,v,z],t<p := by simpa using And.intro hx ⟨hy,hv,hz⟩
  have h := Op.plus.run p hp [x,y,v,z] (.r 1) (.r 3) (by simp [Arg.OK]) (by simp [Arg.OK]) hs
  have plus := save_run _ _ _ _ _ (lens p [x,y,v,z]) h
  apply (followed _ (less p 5 (.r 0) (.c 1)) _ _ plus).trans
  have hmod := Nat.mod_lt (y+z) (by omega : 0<p)
  have hs' : ∀ t∈[(y+z)%p,x,y,v,z],t<p := by simpa using And.intro hmod ⟨hx,hy,hv,hz⟩
  have law := run_less p hp _ hs' (.r 0) (.c 1) (by simp [Arg.OK]) trivial
  change (less p [(y+z)%p,x,y,v,z].length (.r 0) (.c 1)).M.run (encodeTuple (fields p [(y+z)%p,x,y,v,z])) = _
  simpa only [Arg.get_r,Arg.get_c,Nat.mod_eq_of_lt hp,List.getElem?_cons_zero,Option.getD_some,Nat.lt_one_iff] using law
end Foundations.CurveCase
