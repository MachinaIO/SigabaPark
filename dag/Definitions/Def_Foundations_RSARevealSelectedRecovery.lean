import Definitions.Def_Foundations_RSARevealSelected

/-! # Recovering a challenge from the marked output of an RSA reveal client
The selector consumes the client's claimed slot and candidate and dispatches the
selected blinder to the modular quotient or factor-recovery computation. -/
namespace Foundations.RSARevealSelectedRecovery
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires RSATDF
open RSARevealSelected (raw selector selected)
abbrev W := List Bool

theorem hit (w j : ℕ) (n y v a : W) (pre suf : List W) (left right : List Bool) (h : pre.length=left.length) :
    RSARevealSelected.choose w j (unary (j+pre.length)) n y v (pre++a::suf) (left++true::right)=
      true::encodeTuple [a,n,y,v] := by
  induction pre generalizing j left with
  | nil => cases left <;> simp_all [RSARevealSelected.choose]
  | cons x xs ih =>
    cases left with
    | nil => simp at h
    | cons b bs =>
      have ne : unary (j+(x::xs).length) ≠ unary j := by
        intro e;have eq:=congrArg List.length e;simp [unary] at eq
      simp only [List.cons_append,RSARevealSelected.choose,if_neg ne]
      convert ih (j+1) bs (by simpa using h) using 1 <;> simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

noncomputable def tailM (rp : RSA.Params) (bs : Finset ℕ) :=
  let N:=8*(2*rp.primeBits)+5
  let good:=(routeN N [] (.drop 1 .input)).M.andThenLin (RSARevealRecovery.machine rp bs).M
  (SigmaOrClosedChoice.choose 0 N 1 good (routeN 1 [] (.literal [])).M).M
noncomputable def machine (rp : RSA.Params) (bs : Finset ℕ) (ms : List Bool) :=
  (selector (2*rp.primeBits) ms).andThenLin (tailM rp bs)
theorem marked (rp : RSA.Params) (bs : Finset ℕ) (n y v a : W) (pre suf : List W) (left right : List Bool)
    (hl : pre.length=left.length) (hr : suf.length=right.length)
    (width : ∀ z∈[n,y,v]++pre++a::suf,z.length=2*rp.primeBits) :
    (machine rp bs (left++true::right)).run (raw (unary pre.length) v n y (pre++a::suf))=
      (RSARevealRecovery.machine rp bs).M.run (encodeTuple [a,n,y,v]) := by
  let w:=2*rp.primeBits
  have ha : a.length=w:=width _ (by simp)
  have hn : n.length=w:=width _ (by simp)
  have hy : y.length=w:=width _ (by simp)
  have hv : v.length=w:=width _ (by simp)
  have hh:=hit w 0 n y v a pre suf left right hl
  simp only [Nat.zero_add] at hh
  have hsize : (true::encodeTuple [a,n,y,v]).length=8*w+5 := by
    rw [List.length_cons,enc_len];simp [bytes,ha,hn,hy,hv];omega
  rw [machine,Machine.run_andThenLin,selected w _ _ _ _ _ _ (by simp [unary,hl]) hv hn hy
    (by simp [hl,hr]) (fun z hz =>width z (by simpa only [List.append_assoc] using List.mem_append_right [n,y,v] hz)),
    hh,PMF.pure_bind,tailM,SigmaOrClosedChoice.run 0 _ 1 _ _ _ true hsize rfl,if_pos rfl,
    Machine.run_andThenLin,routeN,routing _ _ _ _ hsize,PMF.pure_bind]
  rfl
end Foundations.RSARevealSelectedRecovery
