import Definitions.Def_Foundations_Impl_RSAHashWordCollision
import Definitions.Def_Foundations_Impl_RSAHashChallengeLaw
import Definitions.Def_Foundations_Compose

/-! # Collision game for the binary RSA hash
The setup interface specifies a public word law. The two formatting interfaces
specify the input to the finder and the root extracted from a well-formed
response. Their actual machine costs enter the concrete security inequality. -/

namespace Foundations.RSAHashReduction
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashBridge RSAHashWords
open RSA RSATDF NumberKit
open scoped ENNReal

def low (rp : RSA.Params) := 2*rp.primeBits-3
def key (rp : RSA.Params) (n y : ℕ) := toBits (2*rp.primeBits) n ++ toBits (2*rp.primeBits) y
def inputA (rp : RSA.Params) (B sec n y : ℕ) :=
  encodeTuple [CRHash.paramsWord (params (low rp) B sec),key rp n y]

noncomputable def ans (rp : RSA.Params) (n y : ℕ) (m m' : List Bool) :=
  natWord (2*rp.primeBits) (root n rp.e y (base (m.take (low rp))) (base (m'.take (low rp)))
    (val (m.drop (low rp))) (val (m'.drop (low rp))))

noncomputable def impl (rp : RSA.Params) (B sec : ℕ) (G : Machine) : Impl CRHash.sig where
  machine i := if i=CRHash.Alg.setup then G else machine (low rp) B sec rp.e
  deterministic i hi := by
    split
    · rename_i h; subst i; contradiction
    · exact det _ _ _ _

def Setup (rp : RSA.Params) (B sec T : ℕ) (fb : ℕ × ℕ) (G : Machine) : Prop :=
  G.run (encodeTuple [CRHash.paramsWord (params (low rp) B sec)]) =
    (publicSampler rp T fb).map fun z => encodeTuple [key rp z.1 z.2]

def Pre (rp : RSA.Params) (B sec cap : ℕ) (P : Machine) : Prop :=
  ∀ n y, n < 2^(2*rp.primeBits) → y<n →
    let w := encodeTuple [inputA rp B sec n y,key rp n y]
    P.run (rsaWord rp n y) = PMF.pure w ∧ w.length ≤ cap

def Post (rp : RSA.Params) (B : ℕ) (Q : Machine) : Prop :=
  ∀ n y (m m' : List Bool), n < 2^(2*rp.primeBits) → y<n →
    m.length=low rp+B → m'.length=low rp+B →
    (∃ pq∈primePairs rp.primeBits rp.e, n=modOf pq) → y.Coprime n →
    (∃ x<n, x.Coprime n ∧ x^rp.e%n=y) → m≠m' →
    base (m.take (low rp))^rp.e * y^val (m.drop (low rp)) % n =
      base (m'.take (low rp))^rp.e * y^val (m'.drop (low rp)) % n →
    Q.run (encodeTuple [encodeTuple [m,m'],key rp n y]) = PMF.pure (ans rp n y m m')

private theorem setup_eq {rp B sec T fb G} (h : Setup rp B sec T fb G) :
    CRHash.setup (params (low rp) B sec) (impl rp B sec G) =
      (publicSampler rp T fb).map (fun z => key rp z.1 z.2) :=
  MachAssembly.out1_of_run_map _ _ _ _ _ _ rfl h

theorem widths {rp : RSA.Params} (hℓ : 3≤rp.primeBits) {pq : ℕ × ℕ}
    (h : pq ∈ primePairs rp.primeBits rp.e) :
    low rp+3=2*rp.primeBits ∧ 2^(low rp+1)≤pq.1*pq.2 ∧ pq.1*pq.2<2^(2*rp.primeBits) ∧
      1<(pq.1-1)*(pq.2-1) ∧ rp.e.Coprime ((pq.1-1)*(pq.2-1)) := by
  have hhi := (MachAssembly.primePairs_facts h).2.2.2.2
  simp only [primePairs,Finset.mem_filter,Finset.mem_product] at h
  have h1 := (mem_goodPrimes h.1.1).1
  have h2 := (mem_goodPrimes h.1.2).1
  have h4 := show 4 ≤ 2^(rp.primeBits-1) from (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : 2≤rp.primeBits-1))
  refine ⟨by dsimp [low]; omega,?_,hhi,?_,(Finset.mem_filter.mp h.1.1).2.2.mul_right
    (Finset.mem_filter.mp h.1.2).2.2⟩
  · rw [show low rp+1 = (rp.primeBits-1)+(rp.primeBits-1) by dsimp [low]; omega,pow_add]
    exact Nat.mul_le_mul h1 h2
  · have := Nat.mul_le_mul (show 3≤pq.1-1 by omega) (show 3≤pq.2-1 by omega)
    omega

private def digest (L n y e : ℕ) (m : List Bool) :=
  toBits (L+3) (base (m.take L)^e*y^val (m.drop L)%n)

private theorem hash_eq {rp : RSA.Params} {B sec : ℕ} {G : Machine} {n y : ℕ}
    (hw : low rp+3=2*rp.primeBits) (hl : 2^(low rp+1)≤n) (hn : n<2^(2*rp.primeBits))
    (hy : y<n) (m : List Bool) (hm : m.length=low rp+B) :
    CRHash.hash (params (low rp) B sec) (impl rp B sec G) (key rp n y) m =
      PMF.pure (digest (low rp) n y rp.e m) := by
  have hh := run_hash (low rp) B sec rp.e n y (m.take (low rp)) (m.drop (low rp))
    (by simp [hm]) (by simp [hm]) hl (hw.symm ▸ hn) hy
  unfold RSAHashWords.input at hh
  rw [List.take_append_drop] at hh
  simp only [hw] at hh
  apply MachAssembly.out1_of_run_pure _ _ _ _ _ rfl
  simpa [impl,CRHash.Alg.hash,CRHash.Alg.setup,digest,key,hw] using hh

theorem wellDefined {rp B sec T fb G} (hℓ : 3≤rp.primeBits) (hfb : fb∈primePairs rp.primeBits rp.e)
    (hG : Setup rp B sec T fb G) : CRHash.WellDefined (params (low rp) B sec) (impl rp B sec G) := by
  intro k m hk hm
  rw [setup_eq hG,PMF.support_map] at hk
  obtain ⟨z,hz,rfl⟩ := hk
  rw [publicSampler,PMF.mem_support_bind_iff] at hz
  obtain ⟨pq,hpq,hz⟩ := hz
  rw [PMF.support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  obtain ⟨hw,hl,hn,-⟩ := widths hℓ (MachAssembly.pairSampler_support rp T fb hfb pq hpq)
  have hpos : 1<modOf pq := by
    have ht : 1<2^(low rp+1) := Nat.one_lt_two_pow (by omega)
    exact ht.trans_le hl
  rw [unitLoop,PMF.support_map] at hy
  obtain ⟨o,ho,rfl⟩ := hy
  have hlt : o.getD 1<modOf pq := by
    cases o with
    | none => exact hpos
    | some v => exact Finset.mem_range.mp (Finset.mem_filter.mp
          (MachineLemmas.mem_support_tryLoop_some _ _ _ ho)).1
  dsimp only [modOf] at hlt ⊢
  rw [hash_eq hw hl hn hlt m (by simpa [CRHash.IsMsg,HasLen,params] using hm),prob,
    PMF.toOuterMeasure_pure_apply]
  simp [digest,params]

private theorem winning {rp : RSA.Params} {B sec : ℕ} {G Q : Machine} {pq : ℕ × ℕ}
    (hℓ : 3≤rp.primeBits) (hpq : pq∈primePairs rp.primeBits rp.e) (he : rp.e.Prime)
    (hb : 2^B ≤ rp.e) (hQ : Post rp B Q) {x : ℕ} (hx : x∈units (modOf pq)) (out : List Bool) :
    let n := modOf pq
    let y := x^rp.e%n
    (DLHash.winK (params (low rp) B sec) (impl rp B sec G) (key rp n y) out).toOuterMeasure {b | b=true} ≤
      (Q.run (encodeTuple [out,key rp n y])).toOuterMeasure {natWord (2*rp.primeBits) x} := by
  dsimp only
  obtain ⟨hp,hq,hne,-⟩ := MachAssembly.primePairs_facts hpq
  obtain ⟨hw,hl,hn,hφ,hco⟩ := widths hℓ hpq
  obtain ⟨hx',hxu⟩ := Finset.mem_filter.mp hx
  have hxlt := Finset.mem_range.mp hx'
  have hyp : x^rp.e%modOf pq<modOf pq := Nat.mod_lt _ (show 0<modOf pq from Nat.mul_pos hp.pos hq.pos)
  apply DLHash.toOuterMeasure_le_of_true
  intro ht
  unfold DLHash.winK at ht
  split at ht
  · rename_i m m' hd
    unfold CRHash.isCollision at ht
    split_ifs at ht with h
    · obtain ⟨hm,hm',hneq⟩ := h
      have hlen : m.length = low rp+B := by simpa [CRHash.IsMsg,params,HasLen] using hm
      have hlen' : m'.length = low rp+B := by simpa [CRHash.IsMsg,params,HasLen] using hm'
      simp only [modOf] at ht hyp
      rw [hash_eq hw hl hn hyp m hlen,hash_eq hw hl hn hyp m' hlen',PMF.pure_bind,PMF.pure_map,
        PMF.support_pure,Set.mem_singleton_iff,eq_comm,decide_eq_true_iff] at ht
      have hsmall (w : List Bool) (h : w.length = low rp+B) : base (w.take (low rp)) < modOf pq :=
        (val_lt ((w.take (low rp))++[true])).trans_le (by simpa [h,modOf] using hl)
      have hbit (w : List Bool) (h : w.length = low rp+B) : val (w.drop (low rp)) < rp.e :=
        (val_lt _).trans_le (by simpa [h] using hb)
      have hi := pair_inj (l:=m.take (low rp)) (l':=m'.take (low rp)) (b:=m.drop (low rp))
        (b':=m'.drop (low rp)) (by simp [hlen,hlen']) (by simp [hlen,hlen']) (by simpa using hneq)
      have hv := congrArg val ht
      unfold digest at hv
      have hmW (a : ℕ) : a % modOf pq < 2^(low rp+3) := (Nat.mod_lt _ (show 0<modOf pq from Nat.mul_pos hp.pos hq.pos)).trans (hw.symm ▸ hn)
      simp only [modOf] at hmW
      simp only [ModArith.toBits_lt_val (hmW _)] at hv
      have hr := root_ok hp hq hne he hco hφ hxlt hxu.symm (base_pos _) (hsmall m hlen)
        (base_pos _) (hsmall m' hlen') (hbit m hlen) (hbit m' hlen') hi hv
      simp only [modOf]
      rw [← DLHash.win_le.decodeArgs_eq_some' hd,hQ _ _ _ _ hn hyp hlen hlen' ⟨pq,hpq,rfl⟩
        (by change Nat.gcd (_ % _) _=1; rw [← Nat.gcd_rec,Nat.gcd_comm]; exact hxu.symm.pow_left _)
        ⟨x,hxlt,hxu.symm,rfl⟩ hneq hv,PMF.toOuterMeasure_pure_apply]
      simp [ans,hr,modOf]
    · simp at ht
  · simp at ht


noncomputable def defect (rp : RSA.Params) (T : ℕ) := primeRate rp^T+primeRate rp^T+(15/16 : ℝ)^T

theorem secure {rp B sec T fb G cap P Q k} (hℓ : 3≤rp.primeBits) (hfb : fb∈primePairs rp.primeBits rp.e)
    (he : rp.e.Prime) (hb : 2^B ≤ rp.e) (hG : Setup rp B sec T fb G) (hP : Pre rp B sec cap P)
    (hQ : Post rp B Q) (hk : RSAAssumption.HardAt rp k)
    (hbits : (2:ℝ)^sec*(4*Carry.carryFactor P Q cap+2^k*defect rp T) ≤ 2^k) :
    CRHash.CollisionResistant (params (low rp) B sec) (impl rp B sec G) := by
  classical
  intro A
  let h : (primePairs rp.primeBits rp.e).Nonempty := ⟨fb,hfb⟩
  let R := Carry.carry P A Q cap
  let f := fun z : ℕ × ℕ => ((A.run (inputA rp B sec z.1 z.2)).bind
    (DLHash.winK (params (low rp) B sec) (impl rp B sec G) (key rp z.1 z.2))).toOuterMeasure {b | b=true}
  have hf (z) : f z ≤ 1 := DLHash.toOM_le_one _ _
  have probEq : prob (CRHash.crExp (params (low rp) B sec) (impl rp B sec G) A) (fun b => b=true) =
      (∑' z,publicSampler rp T fb z*f z).toReal := by
    rw [CRHash.crExp,prob_bind_eq,setup_eq hG,tsum_map_mul]
    rfl
  let g := fun z : List Bool × Set (List Bool) => (R.run z.1).toOuterMeasure z.2
  have hg (z) : g z ≤ 1 := DLHash.toOM_le_one _ _
  have hsum : (∑' z,instances rp h z*g z) ≤ 1 :=
    (ENNReal.tsum_le_tsum fun z => mul_le_of_le_one_right' (hg z)).trans_eq (PMF.tsum_coe _)
  have hdom := tsum_mul_le_of_dominated (public_dominated rp h (by omega) T fb) f hf
  rw [ENNReal.ofReal_one,one_mul] at hdom
  have hle : (∑' z,publicIdeal rp h z*f z) ≤ ∑' z,instances rp h z*g z := by
    rw [← public_from_preimages,instances,tsum_bind_mul,tsum_bind_mul]
    apply ENNReal.tsum_le_tsum
    intro pq
    by_cases hm : pq∈(modLaw rp h).support
    · rw [modLaw,Probability.PMF.mem_support_uniformOfFinset_iff] at hm
      obtain ⟨hp,hq,hd,-,hn⟩ := MachAssembly.primePairs_facts hm
      have hn1 : 1<pq.1*pq.2 := by nlinarith [hp.two_le,hq.two_le]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rw [tsum_map_mul,tsum_map_mul]
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases hx : x∈(uniformUnit (pq.1*pq.2)).support
      · rw [uniformUnit,dif_pos hn1,Probability.PMF.mem_support_uniformOfFinset_iff] at hx
        let y := x^rp.e%(pq.1*pq.2)
        have hy : y<pq.1*pq.2 := Nat.mod_lt _ (by omega)
        obtain ⟨ep,ec⟩ := hP _ _ hn hy
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        change ((A.run (inputA rp B sec _ y)).bind _).toOuterMeasure _ ≤
          (R.run (rsaWord rp _ y)).toOuterMeasure _
        rw [show R.run (rsaWord rp (pq.1*pq.2) y) = _ from Carry.run_carry_tuple P A Q cap _ _ _ ep ec,
          PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
        exact ENNReal.tsum_le_tsum fun out => mul_le_mul_of_nonneg_left (winning (G:=G) (sec:=sec)
          hℓ hm he hb hQ hx out) bot_le
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hx,zero_mul,zero_mul]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hm,zero_mul,zero_mul]
  have dpos : 0≤defect rp T := by
    have h₀ := primeRate_nonneg rp (by omega)
    unfold defect; positivity
  have ffin := ne_top_of_le_ne_top ENNReal.one_ne_top hsum
  have adv : prob (CRHash.crExp (params (low rp) B sec) (impl rp B sec G) A) (fun b => b=true) ≤
      R.solveProb (instances rp h) + defect rp T := by
    rw [probEq,solveProb_eq]
    have h₁ := hdom.trans (add_le_add hle le_rfl)
    change _ ≤ (∑' z,instances rp h z*g z) + ENNReal.ofReal (defect rp T) at h₁
    have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ffin,ENNReal.ofReal_ne_top⟩) h₁
    rw [ENNReal.toReal_add ffin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal dpos] at h₂
    exact h₂
  have bound := adv.trans (add_le_add (solve_le rp h R) le_rfl)
  exact winBits_of_reduction (by norm_num : (0:ℝ)≤4) dpos (Machine.one_le_cost A) bound
    (Carry.cost_carry_le P A Q cap) (hk R) hbits

noncomputable def submission (rp : RSA.Params) (B sec : ℕ) (G : Machine) (N k : ℕ) :
    Submission (Foundations.CRHash (params (low rp) B sec)) rsaRegistry where
  impl := impl rp B sec G
  deps := fun i : Fin 2 => if i=0 then [] else [rsaPremise rp k]
  N := N

theorem spec_of_machines : ∃ C : ℕ, ∀ {rp B sec T fb G cap P Q k}, 3≤rp.primeBits →
    fb∈primePairs rp.primeBits rp.e → rp.e.Prime → 2^B ≤ rp.e → Setup rp B sec T fb G →
    Pre rp B sec cap P → Post rp B Q →
    (2:ℝ)^sec*(4*Carry.carryFactor P Q cap+2^k*defect rp T) ≤ 2^k →
    Spec (Foundations.CRHash (params (low rp) B sec)) rsaRegistry
      (submission rp B sec G (G.time+G.descLen+C*(low rp+B+sec+rp.e.size+1)^4) k) := by
  obtain ⟨C,hC⟩ := cost_uniform
  refine ⟨C,fun {rp B sec T fb G cap P Q k} hℓ hfb he hb hG hP hQ hbits => ?_⟩
  constructor
  · intro (i : Fin 2) hi
    change (if i=0 then CRHash.WellDefined _ _ else CRHash.CollisionResistant _ _)
    split_ifs with h
    · exact wellDefined hℓ hfb hG
    · exact secure hℓ hfb he hb hG hP hQ (hi (rsaPremise rp k) (by simp [submission,h])) hbits
  · have hh := hC (low rp) B sec rp.e
    change G.time + (machine (low rp) B sec rp.e).time +
      (G.descLen + (machine (low rp) B sec rp.e).descLen) ≤ _
    change _ ≤ G.time+G.descLen+C*(low rp+B+sec+rp.e.size+1)^4
    omega

end Foundations.RSAHashReduction
