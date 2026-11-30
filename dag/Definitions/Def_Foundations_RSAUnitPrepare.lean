import Definitions.Def_Foundations_RSAUnitRescue
import Definitions.Def_Foundations_RSAUnitAverage

/-! # Routing RSA challenges to the unit inverter or the nonunit recovery machine
All modulus data are read from the challenge. The modulus and exponent widths
are public parameters. The size of the two-way branch is charged explicitly.
-/
namespace Foundations.RSAUnitPrepare
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashWires RSAHashStages ShamirRoot RSATDF MachCommon RSAUnitRescue

def widths (rp : RSA.Params) := [rp.primeBits,rp.e.size,2*rp.primeBits,2*rp.primeBits]
def original (rp : RSA.Params) := tuple [.literal (unary rp.primeBits),
  .literal (RSA.natWord rp.e.size rp.e),.reg 2,.reg 3]

noncomputable def prepare (rp : RSA.Params) :=
  let w := 2*rp.primeBits
  let K := 2*w+2
  ShamirRoot.seq (route (widths rp) (tuple [.reg 2,.reg 3]))
    (ShamirRoot.seq (save [w,w] (.cat (.reg 1) (.reg 0)) (RSAHashPost.gcdStage w))
      (save [K,w,w] (.cat (.reg 0) (.literal (toBits K 2))) (RSAHashUnitBranch.diff true K)))

theorem prefix_run (rp : RSA.Params) (n y : ℕ) (hn : n<2^(2*rp.primeBits)) (hn1 : 1<n) (hy : y<n) :
    let w := 2*rp.primeBits
    (prepare rp).M.run (RSA.rsaWord rp n y) =
      PMF.pure (encodeTuple (ws w (y.gcd n) n y (decide (y.gcd n<2)))) := by
  let w := 2*rp.primeBits
  let K := 2*w+2
  let g := y.gcd n
  let src := [unary rp.primeBits,RSA.natWord rp.e.size rp.e,toBits w n,toBits w y]
  have hs : src.map List.length=widths rp := by simp [src,widths,unary,RSA.natWord,w]
  have hin : RSA.rsaWord rp n y=encodeTuple src := by simp [RSA.rsaWord,RSA.paramsWords,src,natWord_eq_toBits,w]
  have hroute := route_run (widths rp) (tuple [.reg 2,.reg 3]) _ hs
  have hr : eval id (encodeTuple src) src (tuple [.reg 2,.reg 3]) =
      encodeTuple [toBits w n,toBits w y] := by simp [eval_tuple,eval,src]
  rw [hr] at hroute
  have hgd : (save [w,w] (.cat (.reg 1) (.reg 0)) (RSAHashPost.gcdStage w)).M.run
       (encodeTuple [toBits w n,toBits w y])=PMF.pure (encodeTuple [toBits K g,toBits w n,toBits w y]) := by
    apply save_run _ _ _ _ _ (by simp)
    exact RSAHashGCD.run_machine w y n (hy.trans hn) hn hn1
  have hgg : g<2^K := (Nat.gcd_le_right y (by omega)).trans_lt
    (hn.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [K,w];omega)))
  have hf : (save [K,w,w] (.cat (.reg 0) (.literal (toBits K 2))) (RSAHashUnitBranch.diff true K)).M.run
       (encodeTuple [toBits K g,toBits w n,toBits w y]) =
       PMF.pure (encodeTuple (ws w g n y (decide (g<2)))) := by
    unfold ws
    apply save_run _ _ _ _ _ (by simp [K])
    simpa [eval,RSAHashUnitBranch.diff] using RSAHashDifference.run_machine true K g 2 (by dsimp [K];omega) hgg
      ((by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [K];omega))) (by simp)
  rw [hin,prepare,followed _ _ _ _ hroute,followed _ _ _ _ hgd]
  exact hf

noncomputable def unit (rp : RSA.Params) (A : Machine) :=
  ShamirRoot.seq (route (ks (2*rp.primeBits)) (original rp)) ⟨A,A.cost,le_rfl⟩

noncomputable def reduce (rp : RSA.Params) (bs : Finset ℕ) (A : Machine) :=
  ShamirRoot.seq (prepare rp) (branch (bytes (ks (2*rp.primeBits))) (unit rp A) (fallback rp bs))

theorem execution (rp : RSA.Params) (bs : Finset ℕ) (A : Machine) (p q x : ℕ)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q) :
    let n := p*q
    let y := x^rp.e%n
    (reduce rp bs A).M.run (RSA.rsaWord rp n y) =
      if x.Coprime n then A.run (RSA.rsaWord rp n y) else PMF.pure (RSA.natWord (2*rp.primeBits) x) := by
  let w := 2*rp.primeBits
  let n := p*q
  let y := x^rp.e%n
  let b := decide (y.gcd n<2)
  let vs := ws w (y.gcd n) n y b
  obtain ⟨hp,hq,_,_,hn⟩ := MachAssembly.primePairs_facts hpq
  have hn1 : 1<n := by dsimp [n];nlinarith [hp.two_le,hq.two_le]
  have hy : y<n := Nat.mod_lt _ (by omega)
  have hlen := lens w (y.gcd n) n y b
  change (reduce rp bs A).M.run (RSA.rsaWord rp n y)=_
  rw [reduce,followed _ _ _ _ (prefix_run rp n y hn hn1 hy),branch_run _ _ _ _ (by
    rw [enc_len]; exact congrArg bytes hlen)]
  change (if hd (encodeTuple vs).tail then unit rp A else fallback rp bs).M.run (encodeTuple vs)=_
  rw [show hd (encodeTuple vs).tail=b from RSAHashSort.bit_tuple ..]
  have cop : y.Coprime n ↔ x.Coprime n := by
    change (x^rp.e%n).gcd n=1 ↔ _
    rw [←Nat.gcd_rec,Nat.gcd_comm]
    exact Nat.coprime_pow_left_iff (by have := ha.2.2.1;omega) _ _
  have flag : b=true ↔ x.Coprime n := by
    have pos := Nat.gcd_pos_of_pos_right y (by omega : 0<n)
    change decide (y.gcd n<2)=true ↔ _
    rw [decide_eq_true_eq,←cop]
    change _ ↔ y.gcd n=1
    omega
  by_cases hc : x.Coprime n
  · rw [if_pos (flag.mpr hc),if_pos hc,unit]
    have rt := route_run (ks w) (original rp) _ hlen
    have eq : eval id (encodeTuple vs) vs (original rp)=RSA.rsaWord rp n y := by
      simp [original,vs,ws,eval_tuple,eval,RSA.rsaWord,RSA.paramsWords,natWord_eq_toBits,w]
    rw [eq] at rt
    exact followed _ _ _ _ rt
  · rw [if_neg (fun hh => hc (flag.mp hh)),if_neg hc,natWord_eq_toBits]
    have hf := law rp bs p q x ha hg hb hpq hx
    change (fallback rp bs).M.run (encodeTuple vs)=PMF.pure (toBits w (if b then 0 else x)) at hf
    simpa only [if_neg (fun hh => hc (flag.mp hh))] using hf


theorem all_bases (l : ℕ) : MRBasesNZ l (Finset.range (2^l)) := by
  intro n hn h1 _ hc
  let a := n.minFac
  have ha : 1<a := (Nat.minFac_prime (by omega : n≠1)).one_lt
  have hlt : a<n := (Nat.not_prime_iff_minFac_lt (by omega)).mp hc
  have hd : a∣n := Nat.minFac_dvd n
  refine ⟨a,Finset.mem_range.mpr (hlt.trans hn),by rw [Nat.mod_eq_of_lt hlt];omega,?_⟩
  have pos : 0<mrD n := by
    have := two_pow_mrS_mul_mrD n
    by_contra! hz
    rw [show mrD n=0 by omega,mul_zero] at this
    omega
  have divides (k : ℕ) (hk : 0<k) : a∣a^k%n := by
    exact (Nat.dvd_mod_iff hd).mpr (dvd_pow_self _ (by omega))
  rintro (h|⟨i,_,h⟩)
  · have h' := divides _ pos
    rw [h] at h'
    exact (by omega : ¬ a≤1) (Nat.le_of_dvd (by decide) h')
  · have h' := divides (2^i*mrD n) (Nat.mul_pos (by positivity) pos)
    rw [h] at h'
    have he : n-1+1=n := by omega
    have he' : a∣1 := (Nat.dvd_add_iff_right h').2 (he.symm ▸ hd)
    exact (by omega : ¬ a≤1) (Nat.le_of_dvd (by decide) he')

theorem bases_irrelevant (rp : RSA.Params) (bs : Finset ℕ) (A : Machine) :
    reduce rp bs A = reduce rp ∅ A := by rfl

/-- Numeric reconstruction of the branching compiler's clock and code bound. -/
noncomputable def overhead (rp : RSA.Params) (bs : Finset ℕ) (c : ℕ) :=
  let N := bytes (ks (2*rp.primeBits))
  let u := 500000*(route (ks (2*rp.primeBits)) (original rp)).bound*c
  let v := (fallback rp bs).bound
  let m := 4*(N+u+v+2)
  500000*(prepare rp).bound*(500000*(routeN N [] (tuple [.input,.input])).bound*
    (500000*(Carry.onFirstFactor m*u)*(500000*(swap m).bound*
    (500000*(Carry.onFirstFactor m*v)*(pick m).bound))))

end Foundations.RSAUnitPrepare
