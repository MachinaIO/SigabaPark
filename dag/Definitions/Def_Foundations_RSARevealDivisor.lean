import Definitions.Def_Foundations_RSAUnitRescue

/-! # Inverting an RSA challenge from a nonunit blinder

Boneh–Shoup Lemma 13.6, Figure 13.2 line (2). A nonzero nonunit blinder
reveals a proper factor of the runtime modulus, even when the original
challenge is a unit. The program computes the gcd on tape and applies the
existing factor-and-decrypt machine to the original challenge. Its input is
the blinder, modulus and challenge, in that order. -/
namespace Foundations.RSARevealDivisor
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot RSATDF

def layout (w : ℕ) := [w,w,w]
def frame (w : ℕ) := tuple [.literal [false],.reg 0,.reg 2,.reg 3,
  .literal (toBits w 0),.literal (toBits w 0),.literal (toBits 0 0),.literal (toBits 0 0)]

noncomputable def machine (rp : RSA.Params) (bs : Finset ℕ) : Stage :=
  let w := 2*rp.primeBits
  ShamirRoot.seq (save (layout w) (.cat (.reg 0) (.reg 1)) (RSAHashPost.gcdStage w))
    (ShamirRoot.seq (route ((2*w+2)::layout w) (frame w)) (RSAHashFactorBranch.algorithm rp bs 0))

theorem decode (rp : RSA.Params) (bs : Finset ℕ) (p q x a : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q)
    (hpos : 0<a) (hl : a<p*q) (hnc : ¬ a.Coprime (p*q)) :
    let w := 2*rp.primeBits
    let n := p*q
    (machine rp bs).M.run (encodeTuple [toBits w a,toBits w n,toBits w (x^rp.e%n)]) =
      PMF.pure (toBits w x) := by
  dsimp only
  let w := 2*rp.primeBits
  let n := p*q
  let y := x^rp.e%n
  let vs := [toBits w a,toBits w n,toBits w y]
  obtain ⟨hp,hq,hne,_,hN⟩ := MachAssembly.primePairs_facts hpq
  have hn : 1<n := by dsimp [n]; nlinarith [hp.two_le,hq.two_le]
  have hsize : vs.map List.length=layout w := by simp [vs,layout]
  have hgcd : (save (layout w) (.cat (.reg 0) (.reg 1)) (RSAHashPost.gcdStage w)).M.run
      (encodeTuple vs) = PMF.pure (encodeTuple (toBits (2*w+2) (a.gcd n)::vs)) := by
    apply save_run _ _ _ _ _ hsize
    simpa [eval,vs,RSAHashPost.gcdStage] using RSAHashGCD.run_machine w a n (hl.trans hN) hN hn
  change (machine rp bs).M.run (encodeTuple vs) = _
  rw [machine,followed _ _ _ _ hgcd]
  have hfeed := route_run ((2*w+2)::layout w) (frame w) (toBits (2*w+2) (a.gcd n)::vs)
    (by simp [hsize])
  have hout : eval id (encodeTuple (toBits (2*w+2) (a.gcd n)::vs)) (toBits (2*w+2) (a.gcd n)::vs) (frame w) =
      encodeTuple (RSAHashFactorBranch.input false w 0 (a.gcd n) n y 0 0 0 0) := by
    simp [frame,eval_tuple,eval,vs,RSAHashFactorBranch.input]
  rw [hout] at hfeed
  rw [followed _ _ _ _ hfeed]
  rcases RSAUnitRescue.divisors hp hq hne hpos hl hnc with h | h
  · rw [show a.gcd n = p from h]
    exact RSAHashFactorBranch.run_machine rp bs 0 p q x 0 0 0 0 false ha hg hb hpq hx
  · rw [show a.gcd n = q from h]
    have hqp : (q,p)∈RSA.primePairs rp.primeBits rp.e := by
      simp only [RSA.primePairs,Finset.mem_filter,Finset.mem_product] at hpq ⊢
      exact ⟨⟨hpq.1.2,hpq.1.1⟩,hne.symm⟩
    simpa [y,n,Nat.mul_comm q p] using RSAHashFactorBranch.run_machine rp bs 0 q p x 0 0 0 0
      false ha hg hb hqp (by simpa [Nat.mul_comm q p] using hx)

end Foundations.RSARevealDivisor
