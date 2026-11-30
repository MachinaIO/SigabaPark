import Definitions.Def_Foundations_Impl_RSAHashSort

/-! # Collision-to-preimage machine for the RSA hash
The common prefix measures gcd(a,n). Its two branches process the unit-group
collision or recover a runtime factor, derive the private key, and decrypt.
All arithmetic is performed by explicit machines on binary words. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Foundations.RSAHashPost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashWires RSAHashStages ShamirRoot RSATDF RSATDF.MachCommon RSAHashWords

noncomputable def gcdStage (w : ℕ) : Stage :=
  ⟨RSAHashGCD.machine w,BezoutInverseMachine.bound w,RSAHashGCD.cost w⟩
def rawCap (w B : ℕ) := 4*w+2*B
def rawExpr (w B : ℕ) := tuple (rawFields (RSAHashUnitBranch.sizes w B) .input)

noncomputable def algorithm (rp : RSA.Params) (bs : Finset ℕ) (B : ℕ) : Stage :=
  let w := 2*rp.primeBits
  let ks := RSAHashUnitBranch.sizes w B
  let K := 2*w+2
  ShamirRoot.seq (routeN (rawCap w B) [] (rawExpr w B))
    (ShamirRoot.seq (save ks (.cat (.reg 2) (.reg 0)) (gcdStage w))
      (ShamirRoot.seq (save (K::ks) (.cat (.reg 0) (.literal (toBits K 2))) (RSAHashUnitBranch.diff true K))
        (branch (bytes (1::K::ks)) (RSAHashSort.algorithm w B rp.e) (RSAHashFactorBranch.algorithm rp bs B))))

private theorem factor_cases {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (ha : 0<a) (hal : a<p*q) (hc : ¬a.Coprime (p*q)) : a.gcd (p*q)=p ∨ a.gcd (p*q)=q := by
  rw [Nat.gcd_comm]
  by_cases h : p∣a
  · left
    have nq : ¬q∣a := fun hq' => (Nat.not_le_of_lt hal)
      (Nat.le_of_dvd ha (((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd h hq'))
    rw [Nat.mul_comm,Nat.gcd_mul_of_coprime_of_dvd (hq.coprime_iff_not_dvd.mpr nq) h]
  · right
    have hq' : q∣a := by
      by_contra hh
      exact hc ((hp.coprime_iff_not_dvd.mpr h).symm.mul_right (hq.coprime_iff_not_dvd.mpr hh).symm)
    exact Nat.gcd_mul_of_coprime_of_dvd (hp.coprime_iff_not_dvd.mpr h) hq'

private theorem other_unit {a a' y b b' e n : ℕ} (ha : a.Coprime n) (hy : y.Coprime n) (he : 0<e)
    (hh : a^e*y^b%n=a'^e*y^b'%n) : a'.Coprime n := by
  have rr (v : ℕ) : (v%n).gcd n=v.gcd n := by rw [←Nat.gcd_rec,Nat.gcd_comm]
  have h := congrArg (fun z => z.gcd n) hh
  simp only [rr] at h
  have h₁ := (ha.pow_left e).mul_left (hy.pow_left b)
  have h₂ : (a'^e*y^b').Coprime n := h.symm.trans h₁
  exact (Nat.coprime_pow_left_iff he ..).mp (Nat.coprime_mul_iff_left.mp h₂).1

private theorem unit_run {rp : RSA.Params} {p q x a a' b b' B : ℕ} (hℓ : 3≤rp.primeBits)
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hB : 0<B) (he : rp.e.Prime) (hbe : 2^B≤rp.e)
    (hx : x<p*q) (hxu : x.Coprime (p*q)) (ha : a<p*q) (ha' : a'<p*q)
    (hb : b<2^B) (hb' : b'<2^B) (hA : a.Coprime (p*q))
    (hY : (x^rp.e%(p*q)).Coprime (p*q)) (hneq : (a,b)≠(a',b'))
    (hh : a^rp.e*(x^rp.e%(p*q))^b%(p*q)=a'^rp.e*(x^rp.e%(p*q))^b'%(p*q)) :
    let n := p*q
    let w := 2*rp.primeBits
    let ws := RSAHashFactorBranch.input true w B (a.gcd n) n (x^rp.e%n) a a' b b'
    (RSAHashSort.algorithm w B rp.e).M.run (encodeTuple ws)=PMF.pure (toBits w x) := by
  obtain ⟨hp,hq,hne,-,hn⟩ := MachAssembly.primePairs_facts hpq
  let n := p*q
  let y := x^rp.e%n
  haveI : NeZero n := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hA' := other_unit hA hY he.pos hh
  let A := ZMod.unitOfCoprime a hA
  let A' := ZMod.unitOfCoprime a' hA'
  let X := ZMod.unitOfCoprime x hxu
  let Y := ZMod.unitOfCoprime y hY
  have hcol : A^rp.e*Y^b=A'^rp.e*Y^b' := by
    apply Units.ext
    change ((a:ZMod n)^rp.e*(y:ZMod n)^b)=((a':ZMod n)^rp.e*(y:ZMod n)^b')
    rw [←Nat.cast_pow,←Nat.cast_pow,←Nat.cast_pow,←Nat.cast_pow,←Nat.cast_mul,←Nat.cast_mul,
      ZMod.natCast_eq_natCast_iff]
    exact hh
  have hX : X^rp.e=Y := by
    apply Units.ext
    simp [X,Y,y,n,ZMod.natCast_mod]
  have horder : (Nat.card (ZMod n)ˣ).Coprime rp.e := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne),
      Nat.totient_prime hp,Nat.totient_prime hq]
    exact (RSAHashReduction.widths hℓ hpq).2.2.2.2.symm
  have hi : Function.Injective (fun z : (ZMod n)ˣ => z^rp.e) := (powCoprime horder).injective
  have hbb : b≠b' := by
    rintro rfl
    have h := congrArg (fun u : (ZMod n)ˣ => (u:ZMod n).val) (hi (mul_right_cancel hcol))
    apply hneq
    exact Prod.ext (by simpa [A,A',ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt ha'] using h) rfl
  have hn1 : 1<n := by dsimp [n];nlinarith [hp.two_le,hq.two_le]
  have hy : y<n := Nat.mod_lt _ (by omega)
  have vX : (X:ZMod n).val=x := ZMod.val_natCast_of_lt hx
  have vY : (Y:ZMod n).val=y := ZMod.val_natCast_of_lt hy
  have vA : (A:ZMod n).val=a := ZMod.val_natCast_of_lt ha
  have vA' : (A':ZMod n).val=a' := ZMod.val_natCast_of_lt ha'
  have H := RSAHashSort.run_machine (n:=n) (2*rp.primeBits) B rp.e (a.gcd n)
      Y A A' X b b' hn1 hn hB hbb hb hb' he hbe hcol hX hi
  dsimp only at H
  rw [vX,vY,vA,vA'] at H
  exact H

theorem law (rp : RSA.Params) (bs : Finset ℕ) (B : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hlt : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hB : 0<B) (he : rp.e.Prime) (hbe : 2^B≤rp.e) :
    RSAHashPostInput.Numeric rp B (algorithm rp bs B).M := by
  intro n y a a' b b' hpq hn hy hunit him ha₀ hal ha₁ hal' hb hb' hneq hh
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := hpq
  obtain ⟨x,hx,hxu,rfl⟩ := him
  let n := p*q
  let w := 2*rp.primeBits
  let K := 2*w+2
  let y := x^rp.e%n
  let g := a.gcd n
  let ws := [toBits w n,toBits w y,toBits w a,toBits w a',toBits B b,toBits B b']
  let ks := RSAHashUnitBranch.sizes w B
  have hws : ws.map List.length=ks := by simp [ws,ks,RSAHashUnitBranch.sizes]
  have rawlen : ws.flatten.length=rawCap w B := by simp [ws,rawCap]; omega
  have raw : (routeN (rawCap w B) [] (rawExpr w B)).M.run ws.flatten=PMF.pure (encodeTuple ws) := by
    rw [routeN,routing _ _ _ _ rawlen,rawExpr,eval_tuple]
    change PMF.pure (encodeTuple ((rawFields ks .input).map _))=_
    rw [←hws,raw_fields _ _ _ _ rfl]
  have hG : (save ks (.cat (.reg 2) (.reg 0)) (gcdStage w)).M.run (encodeTuple ws) =
      PMF.pure (encodeTuple (toBits K g::ws)) := by
    apply save_run _ _ _ _ _ hws
    exact RSAHashGCD.run_machine w a n (hal.trans hn) hn (by
      obtain ⟨hp,hq,-⟩ := MachAssembly.primePairs_facts hpq; dsimp [n];nlinarith [hp.two_le,hq.two_le])
  have hgg : g<2^K := (Nat.gcd_le_left n ha₀).trans_lt (hal.trans (hn.trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [w,K];omega))))
  let flag := decide (g<2)
  have hf : (save (K::ks) (.cat (.reg 0) (.literal (toBits K 2))) (RSAHashUnitBranch.diff true K)).M.run
      (encodeTuple (toBits K g::ws))=PMF.pure (encodeTuple ([flag]::toBits K g::ws)) := by
    apply save_run _ _ _ _ _ (by simp [hws])
    simpa only [eval,List.getElem?_cons_zero,Option.getD_some,List.map_id_fun,id_eq,flag,RSAHashUnitBranch.diff,ite_true] using RSAHashDifference.run_machine true K g 2 (by dsimp [K];omega) hgg
      (by exact (by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [K];omega))) (by intro h;contradiction)
  obtain ⟨hp,hq,hne,-⟩ := MachAssembly.primePairs_facts hpq
  obtain ⟨_,_,_,hφ,hco⟩ := RSAHashReduction.widths (RSATDF.Gen.width_facts rp ha).1 hpq
  have hr := root_ok hp hq hne he hco hφ hx hxu ha₀ hal ha₁ hal' (hb.trans_le hbe) (hb'.trans_le hbe) hneq hh
  dsimp only [modOf,Prod.fst,Prod.snd] at hr ⊢
  rw [natWord_eq_toBits,hr]
  change (algorithm rp bs B).M.run _=PMF.pure (toBits w x)
  have hin : ws.flatten=toBits w n ++ toBits w y ++ toBits w a ++ toBits w a' ++ toBits B b ++ toBits B b' := by simp [ws,List.append_assoc]
  rw [←hin,algorithm,followed _ _ _ _ raw,followed _ _ _ _ hG,followed _ _ _ _ hf,
    branch_run _ _ _ _ (by rw [enc_len];simp [hws,K,w,ks]),RSAHashSort.bit_tuple]
  have gp : 0<g := Nat.gcd_pos_of_pos_left n ha₀
  by_cases hc : a.Coprime n
  · have eg : flag=true := decide_eq_true (by change a.gcd n<2;rw [show a.gcd n=1 from hc];decide)
    rw [eg,if_pos rfl]
    exact unit_run (RSATDF.Gen.width_facts rp ha).1 hpq hB he hbe hx hxu hal hal' hb hb' hc hunit hneq hh
  · have hng : ¬g<2 := by change ¬a.gcd n<2;change a.gcd n≠1 at hc;dsimp [g] at gp;omega
    have hfl : flag=false := decide_eq_false hng
    rw [if_neg (by simp [hfl])]
    rcases factor_cases hp hq hne ha₀ hal hc with hgp|hgq
    · change _ = _
      simpa [ws,g,n,y,K,RSAHashFactorBranch.input,hgp] using
        RSAHashFactorBranch.run_machine rp bs B p q x a a' b b' flag ha hg hlt hpq hx
    · have hs : (q,p)∈RSA.primePairs rp.primeBits rp.e := by
        simp only [RSA.primePairs,Finset.mem_filter,Finset.mem_product] at hpq ⊢
        exact ⟨⟨hpq.1.2,hpq.1.1⟩,Ne.symm hpq.2⟩
      simpa [ws,g,n,y,K,RSAHashFactorBranch.input,hgq,Nat.mul_comm q p] using
        RSAHashFactorBranch.run_machine rp bs B q p x a a' b b' flag ha hg hlt hs (by simpa [modOf,Nat.mul_comm q p] using hx)

end Foundations.RSAHashPost
