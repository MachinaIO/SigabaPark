import Definitions.Def_Foundations_Impl_NaorHandler
import Definitions.Def_Foundations_CramerShoup_Kit
import Definitions.Def_Foundations_Impl_NaorMachines

/-! # Fixed-mask PRG distinguishers and Naor bit commitment
A distinguisher for each fixed receiver string runs the adversary on its real public
input, answers the first valid bit pair using the PRG challenge, and extracts the
adversary's output. A uniform cost bound permits averaging over public strings. -/
namespace Foundations.NaorCommitment.Reduction
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape Cslib StreamCipher
open NaorCommitment.Handler

def w0 (sec : ℕ) (r : List Bool) := Commitment.advInput (params sec) r

private noncomputable def withHandler (P : PostKit) (p : PRG.Params) (sec : ℕ) (r : List Bool)
    (A : Machine 1) (H : Fin 1 → Routine (3+3)) :=
  (A.inlineOracleInit H (w0 sec r) (stBound p) (q0 p+q1 p*1) p.outLen).andThenLin (P.M (postLen p A))

noncomputable def red (p : PRG.Params) (sec : ℕ) (r : List Bool) (b : Bool) (A : Machine 1) :=
  withHandler postKit p sec r A (routine p r b)

theorem relabel_run (p : PRG.Params) (r z : List Bool) (b : Bool) (A : Machine 1) (w : List Bool) :
    A.runWith (oracle p r b) w (some z) =
    (A.runWith (padOracle (PMF.pure z) b r) w false).map (fun x => (x.1,relabel z x.2)) := by
  unfold Machine.runWith
  apply OneShot.runWith_relabel _ _ (relabel z) _ _ false
  intro q s
  cases s <;> cases h : selected b q <;> simp [relabel,oracle,padOracle,h]

private theorem project_output (P : PostKit) (p : PRG.Params) (sec : ℕ) (r : List Bool) (b : Bool) (A : Machine 1)
    (H : Fin 1 → Routine (3+3))
    (hH : HandlesP A H (oracle p r b) (encSt p) (InvSt p) (q0 p) (q1 p) p.outLen)
    (z : List Bool) (hz : z.length = p.outLen) :
    (withHandler P p sec r A H).run (PRG.challengeWord p z) [true] =
    (A.runWith (padOracle (PMF.pure z) b r) (w0 sec r) false).toOuterMeasure {x | x.1 = [true]} := by
  have hinl := A.run_inlineOracleInitP H (w0 sec r) (oracle p r b)
    (encSt p) (InvSt p) (stBound p) (q0 p) (q1 p) p.outLen hH
    (length_encSt_le p) (some z) (fun z' h => by cases h; exact hz) _ rfl
  unfold withHandler
  rw [show PRG.challengeWord p z = encSt p (some z) from rfl, Machine.run_andThenLin,hinl,
    relabel_run,PMF.map_comp,PMF.bind_map,PMF.bind_apply,PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ (A.runWith (padOracle (PMF.pure z) b r) (w0 sec r) false).support
  · have hlen : (pairOut x.1 (encSt p (relabel z x.2))).length ≤ postLen p A := by
      have hu := length_output_le A _ _ _ x hx
      have hv : (encSt p (relabel z x.2)).length ≤ stBound p := by
        refine length_encSt_le p _ fun z' h => ?_
        unfold relabel at h
        split_ifs at h
        cases h; exact hz
      simp only [pairOut,List.length_append,List.length_cons,postLen]
      have hh : (dbl (encSt p (relabel z x.2))).length = 2*(encSt p (relabel z x.2)).length := by
        simp [dbl,List.length_flatMap]; ring
      omega
    simp only [Function.comp_apply]
    rw [P.law _ _ _ hlen]
    by_cases h : x.1 = [true] <;> simp [h,Set.indicator]
  · simp [Set.indicator,(PMF.apply_eq_zero_iff _ _).mpr hx]

theorem red_run (p : PRG.Params) (sec : ℕ) (r : List Bool) (b : Bool) (A : Machine 1)
    (hr : r.length = p.outLen) (z : List Bool) (hz : z.length = p.outLen) :
    (red p sec r b A).run (PRG.challengeWord p z) [true] =
    (A.runWith (padOracle (PMF.pure z) b r) (w0 sec r) false).toOuterMeasure {x | x.1 = [true]} := by
  rw [red]
  exact project_output postKit p sec r b A (routine p r b) (handles p r b hr A) z hz

def wordLen (sec n : ℕ) := 2*(Commitment.paramsWord (params sec)).length+2*n+2
def inlineBound (p : PRG.Params) (sec : ℕ) :=
  let Z := 10+60*sizeBound p
  let W := wordLen sec p.outLen
  10*(360*3^7*(Z+4)*(42+Z))*((W+2)*(W+3))+(q0 p+q1 p+2*p.outLen+4+17)+4*stBound p+21

noncomputable def factor (p : PRG.Params) (sec : ℕ) :=
  (498960*postKit.D+11)*inlineBound p sec + postKit.c₁+
    (10+postKit.c₀+postKit.c₁*(2+2*stBound p))

theorem inline_le (p : PRG.Params) (sec : ℕ) (r : List Bool) (b : Bool) (hr : r.length=p.outLen) :
    initFactorP (routine p r b) (q0 p) (q1 p) p.outLen (w0 sec r).length (stBound p) ≤
      inlineBound p sec := by
  let S := (program p r b).size
  have hp := (DHM.size_le_of_loopFree (program_lf p r b)).trans
    (Nat.mul_le_mul_left 60 (count_le p r b hr))
  have hs : ∀ o, (routine p r b o).states = S := fun _ => XProg.card_state (.prog _)
  have hw : (w0 sec r).length = wordLen sec p.outLen := by
    simp [w0,Commitment.advInput,wordLen,Prog.encodeTuple_cons,Prog.encodeTuple_nil,hr]; omega
  let Z := 10+60*sizeBound p
  have hZ : 1+(9+S) ≤ Z := by dsimp [S,Z]; omega
  have hsize (a : ℕ) : Nat.size a ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold initFactorP initFactor inlineBound linDescFactor fixFactor
  simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul,hw,mul_one]
  have hfix : Nat.size (wordLen sec p.outLen+2)+1 ≤ wordLen sec p.outLen+3 := by
    have := hsize (wordLen sec p.outLen+2)
    omega
  have hlast : 4*(2*1+2+3)+14+Nat.size (1+(9+S)) ≤ 42+Z := by
    have := hsize (1+(9+S))
    omega
  gcongr

theorem red_cost (p : PRG.Params) (sec : ℕ) (r : List Bool) (b : Bool) (A : Machine 1)
    (hr : r.length = p.outLen) : (red p sec r b A).cost ≤ factor p sec * A.cost := by
  let I := A.inlineOracleInit (routine p r b) (w0 sec r) (stBound p) (q0 p+q1 p*1) p.outLen
  have hIc : I.cost ≤ inlineBound p sec * A.cost :=
    (A.cost_inlineOracleInitP_le _ _ _ _ _ _).trans (Nat.mul_le_mul_right _ (inline_le p sec r b hr))
  have hIt : I.time ≤ I.cost := Machine.time_le_cost I
  have ht := Machine.time_andThenLin_le I (postKit.M (postLen p A))
  have hd := Machine.descLen_andThenLin_le I (postKit.M (postLen p A))
  have hPt := postKit.time_le (postLen p A)
  have hPd := postKit.descLen_le (postLen p A)
  have hA1 : 1 ≤ A.cost := Machine.one_le_cost A
  have hAt : A.time ≤ A.cost := by unfold Machine.cost; omega
  have hd' : (I.andThenLin (postKit.M (postLen p A))).descLen ≤ 498960 * postKit.D * inlineBound p sec * A.cost := by
    calc _ ≤ 498960 * I.cost * (postKit.M (postLen p A)).descLen := hd
      _ ≤ 498960 * (inlineBound p sec * A.cost) * postKit.D := by gcongr
      _ = _ := by ring
  have hPt' : (postKit.M (postLen p A)).time ≤ postKit.c₁ * A.cost + postKit.c₀ + postKit.c₁ * (2 + 2 * stBound p) := by
    have hPt2 : (postKit.M (postLen p A)).time ≤ postKit.c₁ * (A.time + 2 + 2 * stBound p) + postKit.c₀ := hPt
    have : postKit.c₁ * (A.time + 2 + 2 * stBound p) ≤ postKit.c₁ * A.cost + postKit.c₁ * (2 + 2 * stBound p) := by
      rw [show A.time + 2 + 2 * stBound p = A.time + (2 + 2 * stBound p) by ring, mul_add]
      gcongr
    omega
  have hc : (10 + postKit.c₀ + postKit.c₁ * (2 + 2 * stBound p)) ≤
      (10 + postKit.c₀ + postKit.c₁ * (2 + 2 * stBound p)) * A.cost := Nat.le_mul_of_pos_right _ hA1
  have hcost : (red p sec r b A).cost =
      (I.andThenLin (postKit.M (postLen p A))).time + (I.andThenLin (postKit.M (postLen p A))).descLen := rfl
  have hIt' : 11 * I.time ≤ 11 * inlineBound p sec * A.cost := by
    have := hIt.trans hIc
    calc 11 * I.time ≤ 11 * (inlineBound p sec * A.cost) := by omega
      _ = _ := by ring
  rw [hcost]
  have e : factor p sec * A.cost = 498960 * postKit.D * inlineBound p sec * A.cost +
      11 * inlineBound p sec * A.cost + postKit.c₁ * A.cost +
      (10 + postKit.c₀ + postKit.c₁ * (2 + 2 * stBound p)) * A.cost := by
    unfold factor; ring
  rw [e]
  omega

theorem accept_fixed (p : PRG.Params) (sec : ℕ) (r : List Bool) (hr : r.length = p.outLen)
    (b : Bool) (A : Machine 1) (μ : PMF (List Bool)) (hw : ∀ z ∈ μ.support, z.length = p.outLen) :
    (red p sec r b A).acceptProb (μ.map (PRG.challengeWord p)) =
    outputsOne (A.runWith (padOracle μ b r) (w0 sec r) false) := by
  rw [presample_at]
  unfold Machine.acceptProb outputsOne prob
  congr 1
  rw [PMF.bind_map,PMF.bind_apply,PMF.toOuterMeasure_bind_apply]
  apply tsum_congr
  intro z
  by_cases hz : z ∈ μ.support
  · rw [Function.comp_apply,red_run _ _ _ _ _ hr z (hw z hz)]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hz,zero_mul,zero_mul]

theorem secureHiding {p : PRG.Params} {sec G I} {g : Impl PRG.sig}
    (h : Laws sec p.seedLen p.outLen G I)
    (hg : ∀ s, s.length = p.seedLen → PRG.gen p g s = PMF.pure (G s))
    (hs : PRG.Secure p g) (hl : 2^(sec+2)*factor p sec ≤ 2^p.secBits) :
    Commitment.Hiding (params sec) I := by
  intro A
  let μ := (uniformWord p.seedLen).map G
  have hw : ∀ z ∈ μ.support, z.length = p.outLen := by
    intro z hz
    obtain ⟨s,hss,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact h.width s (BitString.length_of_mem_support_uniformList hss)
  let expR (b : Bool) (r : List Bool) := A.runWith (padOracle μ b r) (w0 sec r) false
  let ε := Real.sqrt (A.cost / (2:ℝ)^sec)
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hpow : (0:ℝ) < 2^sec := by positivity
  have heq : ε^2 = A.cost / (2:ℝ)^sec := Real.sq_sqrt (by positivity)
  have hε' : (2:ℝ)^sec * ε^2 = A.cost := by rw [heq]; field_simp
  have hbits : (2:ℝ)^sec * 4 * factor p sec ≤ 2^p.secBits := by
    have hh := (Nat.cast_le (α := ℝ)).mpr hl
    push_cast at hh
    rw [pow_add] at hh
    linarith
  have point (r : List Bool) (hr : r.length=p.outLen) :
      |outputsOne (expR false r) - outputsOne (expR true r)| ≤ ε := by
    let a := fun b => outputsOne (expR b r)
    let i := outputsOne (A.runWith (padOracle (uniformWord p.outLen) true r) (w0 sec r) false)
    have fpos : (0:ℝ) < factor p sec := by
      have h₁ := (red p sec r false A).one_le_cost
      have h₂ := red_cost p sec r false A hr
      exact_mod_cast Nat.pos_of_mul_pos_right (by omega : 0 < factor p sec*A.cost)
    have step (b : Bool) : (2:ℝ)^sec*4*(a b-i)^2 ≤ A.cost := by
      have he := hs (red p sec r b A)
      unfold IndistBits at he
      rw [gen_real hg,accept_fixed p sec r hr b A μ hw,PRG.idealInstance,
        accept_fixed p sec r hr b A _ (fun _ hz => BitString.length_of_mem_support_uniformList hz)] at he
      have ei : padOracle (uniformWord p.outLen) b r = padOracle (uniformWord p.outLen) true r := by
        cases b <;> first | rfl | exact ideal_oracle _ _
      rw [ei] at he
      have hm : (2:ℝ)^p.secBits*(a b-i)^2 ≤ factor p sec * A.cost :=
        he.trans (by exact_mod_cast red_cost p sec r b A hr)
      apply le_of_mul_le_mul_right (a := (factor p sec:ℝ)) _ fpos
      calc
        _ = ((2:ℝ)^sec*4*factor p sec)*(a b-i)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbits (sq_nonneg _)
        _ ≤ _ := hm.trans_eq (mul_comm _ _)
    have hx : (2:ℝ)^sec*(a false-a true)^2 ≤ A.cost := by
      nlinarith [step false,step true,mul_nonneg hpow.le (sq_nonneg (a false+a true-2*i))]
    rw [← hε'] at hx
    have ha := le_of_mul_le_mul_left hx hpow
    exact (sq_le_sq₀ (abs_nonneg _) hε).mp (by rwa [sq_abs])
  have avg := CSKit.abs_outer_bind_sub_le (uniformWord p.outLen) (expR false) (expR true)
    {x | x.1 = [true]} (fun r hr => point r (BitString.length_of_mem_support_uniformList hr))
  unfold IndistBits
  rw [real_game h,real_game h]
  change (2:ℝ)^sec*(outputsOne ((uniformWord p.outLen).bind (expR false)) -
    outputsOne ((uniformWord p.outLen).bind (expR true)))^2 ≤ A.cost
  rw [← hε']
  apply mul_le_mul_of_nonneg_left _ hpow.le
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) avg 2

noncomputable def submission {k n} (g : Tapes.Generator k n) (sec : ℕ) (R : Registry) :
    Submission (Commitment (params sec)) R where
  impl := Tapes.impl g sec
  deps _ := []
  N := Tapes.jointBound (Commitment.paramsWord (params sec)).length k n g.body.pcount

theorem spec (R : Registry) (p : PRG.Params) (sec : ℕ) (g : Tapes.Generator p.seedLen p.outLen)
    (I : Impl PRG.sig) (hg : ∀ s, s.length = p.seedLen → PRG.gen p I s = PMF.pure (g.fn s))
    (hs : PRG.Secure p I) (hl : 2^(sec+2)*factor p sec ≤ 2^p.secBits)
    (hb : sec+2*p.seedLen ≤ p.outLen) :
    Spec (Commitment (params sec)) R (submission g sec R) := by
  have h := Tapes.laws g sec
  constructor
  · intro (i : Fin 3) _
    change (if i = 0 then Commitment.Correct _ _ else if i = 1 then Commitment.Hiding _ _ else
      Commitment.Binding _ _)
    split
    · exact correct h
    · split
      · exact secureHiding h hg hs hl
      · exact binding h hb
  · exact Tapes.joint_cost g sec

end Foundations.NaorCommitment.Reduction
