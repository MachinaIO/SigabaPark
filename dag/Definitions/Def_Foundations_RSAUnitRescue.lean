import Definitions.Def_Foundations_Impl_RSAHashPost

/-! # RSA recovery on the nonunit branch of Theorem 10.5
The gcd, comparison and RSA arithmetic machines are the same compiled
components as in the RSA compression proof. A zero image is handled before
the proper-divisor branch. The machine receives a runtime modulus and image.
-/
namespace Foundations.RSAUnitRescue
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires RSATDF
abbrev Wd := List Bool
def ks (w : ℕ) := [1,2*w+2,w,w]
def ws (w g n y : ℕ) (unit : Bool) := [[unit],toBits (2*w+2) g,toBits w n,toBits w y]
theorem lens (w g n y : ℕ) (b : Bool) : (ws w g n y b).map List.length = ks w := by simp [ws,ks]

def lit0 (w : ℕ) : Expr := .literal (toBits w 0)
def factorExpr (w : ℕ) := tuple [.reg 1,.reg 2,.reg 3,.reg 4,lit0 w,lit0 w,lit0 0,lit0 0]

noncomputable def factorPath (rp : RSA.Params) (bs : Finset ℕ) :=
  let w := 2*rp.primeBits
  ShamirRoot.seq (route (1::ks w) (factorExpr w)) (RSAHashFactorBranch.algorithm rp bs 0)

noncomputable def fallback (rp : RSA.Params) (bs : Finset ℕ) :=
  let w := 2*rp.primeBits
  let z := save (ks w) (.cat (.reg 3) (.literal (toBits w 1))) (RSAHashUnitBranch.diff true w)
  let k := 1::ks w
  branch (bytes (ks w)) (route (ks w) (lit0 w)) (ShamirRoot.seq z
    (branch (bytes k) (route k (lit0 w)) (factorPath rp bs)))

theorem divisors {p q y : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hy : 0<y) (hl : y<p*q) (hn : ¬ y.Coprime (p*q)) : y.gcd (p*q)=p ∨ y.gcd (p*q)=q := by
  rw [Nat.gcd_comm]
  by_cases h : p∣y
  · left
    have no : ¬q∣y := fun hq' => (Nat.not_le_of_lt hl)
      (Nat.le_of_dvd hy (((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd h hq'))
    rw [Nat.mul_comm,Nat.gcd_mul_of_coprime_of_dvd (hq.coprime_iff_not_dvd.mpr no) h]
  · right
    have hq' : q∣y := by
      by_contra hh
      exact hn ((hp.coprime_iff_not_dvd.mpr h).symm.mul_right (hq.coprime_iff_not_dvd.mpr hh).symm)
    exact Nat.gcd_mul_of_coprime_of_dvd (hp.coprime_iff_not_dvd.mpr h) hq'

theorem law (rp : RSA.Params) (bs : Finset ℕ) (p q x : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q) :
    let w := 2*rp.primeBits
    let n := p*q
    let y := x^rp.e%n
    let g := y.gcd n
    let b := decide (g<2)
    (fallback rp bs).M.run (encodeTuple (ws w g n y b)) = PMF.pure (toBits w (if b then 0 else x)) := by
  dsimp only
  let w := 2*rp.primeBits
  let n := p*q
  let y := x^rp.e%n
  let g := y.gcd n
  let b := decide (g<2)
  let vs := ws w g n y b
  have hl := lens w g n y b
  change vs.map List.length = ks w at hl
  obtain ⟨hp,hq,hne,hn1,hn⟩ := MachAssembly.primePairs_facts hpq
  have hn2 : 1<n := by dsimp [n]; nlinarith [hp.two_le,hq.two_le]
  have hw : 0<w := by have := (Gen.width_facts rp ha).1;dsimp [w];omega
  have hy : y<n := Nat.mod_lt _ (by omega)
  have htwo : 1<2^w := Nat.one_lt_pow (by omega) (by decide)
  change (fallback rp bs).M.run (encodeTuple vs) = PMF.pure (toBits w (if b then 0 else x))
  rw [fallback,branch_run _ _ _ _ (by simpa [enc_len] using congrArg bytes hl)]
  have hbit : hd (encodeTuple vs).tail=b := RSAHashSort.bit_tuple .. 
  rw [hbit]
  split_ifs with hb'
  · rw [route_run _ _ _ hl];simp [eval,lit0,w]
  · have hz : (save (ks w) (.cat (.reg 3) (.literal (toBits w 1))) (RSAHashUnitBranch.diff true w)).M.run
        (encodeTuple vs) = PMF.pure (encodeTuple ([decide (y<1)]::vs)) := by
      apply save_run _ _ _ _ _ hl
      simpa [eval,vs,ws,RSAHashUnitBranch.diff] using RSAHashDifference.run_machine true w y 1 hw (hy.trans hn) htwo (by simp)
    rw [followed _ _ _ _ hz,branch_run _ _ _ _ (by simp [enc_len,hl,w]),RSAHashSort.bit_tuple]
    have hlen : ([decide (y<1)]::vs).map List.length=1::ks w := by simp [hl]
    by_cases hy0 : y=0
    · have hd : n∣x^rp.e := Nat.dvd_of_mod_eq_zero hy0
      have h1 := hp.dvd_of_dvd_pow ((dvd_mul_right p q).trans hd)
      have h2 := hq.dvd_of_dvd_pow ((dvd_mul_left q p).trans hd)
      have h0 := Nat.eq_zero_of_dvd_of_lt (((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd h1 h2) hx
      rw [if_pos (by simp [hy0]),route_run _ _ _ hlen,h0];simp [eval,lit0,w]
    · rw [if_neg (by simp [show ¬y<1 by omega]),factorPath]
      have fr := route_run (1::ks w) (factorExpr w) _ hlen
      have arg : eval id (encodeTuple ([decide (y<1)]::vs)) ([decide (y<1)]::vs) (factorExpr w) =
          encodeTuple (RSAHashFactorBranch.input b w 0 g n y 0 0 0 0) := by
        simp [factorExpr,eval_tuple,eval,lit0,vs,ws,RSAHashFactorBranch.input]
      rw [arg] at fr
      rw [followed _ _ _ _ fr]
      have hnc : ¬y.Coprime n := fun hc => hb' (decide_eq_true (by change y.gcd n<2;rw [show y.gcd n=1 from hc];decide))
      rcases divisors hp hq hne (by omega) hy hnc with hgp|hgq
      · rw [show g=p from hgp]
        exact RSAHashFactorBranch.run_machine rp bs 0 p q x 0 0 0 0 b ha hg hb hpq hx
      · have hqp : (q,p)∈RSA.primePairs rp.primeBits rp.e := by
          simp only [RSA.primePairs,Finset.mem_filter,Finset.mem_product] at hpq ⊢
          exact ⟨⟨hpq.1.2,hpq.1.1⟩,Ne.symm hpq.2⟩
        rw [show g=q from hgq]
        simpa [w,n,y,Nat.mul_comm q p] using
          RSAHashFactorBranch.run_machine rp bs 0 q p x 0 0 0 0 b ha hg hb hqp (by simpa [Nat.mul_comm q p] using hx)

end Foundations.RSAUnitRescue
