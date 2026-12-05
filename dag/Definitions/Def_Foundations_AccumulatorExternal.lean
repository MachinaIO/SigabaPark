import Definitions.Def_Foundations_AccumulatorRaw

/-! # Binding for the external accumulator opening format (Boneh–Shoup §10.9)
The forger returns commitment, message, membership witness, nonmembership
witness, sign and magnitude. The reduction obtains the modulus from its
challenge and saves it across the call to the forger. -/
namespace Foundations.AccumulatorExternal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open GlueP GGMHM

def cap (L E M : ℕ) := 60*(L+E+M+1)
def pre (N : ℕ) : Prog 42 := .prim (.copy 3 1) ⨾ frmL 4 N [1,2] ⨾ frmL 41 N [4,3]
def post (N : ℕ) : Prog 42 := rdL 1 39 N [3,4,5,6,7,8] ⨾ frmL 41 N [4,2,3,5,6,7,8]
noncomputable def start (N : ℕ) := parseM [1,2] (pre N) N N
noncomputable def finish (N : ℕ) := parseM [1,2] (post N) N N

theorem preFlags (N : ℕ) : (pre N).LoopFree ∧ (pre N).CoinFree :=
  ⟨⟨trivial,lf_frmL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq rfl
    (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))⟩
theorem postFlags (N : ℕ) : (post N).LoopFree ∧ (post N).CoinFree :=
  ⟨⟨lf_rdL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (cf_frmL ..)⟩

def formatCost (N : ℕ) := KM*(120*N+120)^2

theorem start_cost (N : ℕ) : (start N).cost ≤ formatCost N := by
  apply (cost_parseM_le _ (preFlags N).1 N N).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [pre,pcount,pcount_frmL];omega
theorem finish_cost (N : ℕ) : (finish N).cost ≤ formatCost N := by
  apply (cost_parseM_le _ (postFlags N).1 N N).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [post,pcount,pcount_frmL,pcount_rdL];omega

theorem start_run (L E M : ℕ) (z : AccumulatorBinding.Instance L) :
    (start (cap L E M)).run (AccumulatorBinding.publicWord z) =
      PMF.pure (encodeTuple [AccumulatorBinding.publicWord z,toBits L z.1.val]) := by
  let ws := [toBits L z.1.val,toBits L (z.2 : ZMod z.1.val).val]
  rw [start,AccumulatorBinding.publicWord,run_parseM _ (by unfold Reserved;decide) _ (preFlags ..).1
    (preFlags ..).2 _ _ ws rfl (by simp [ws,cap];omega) (by simp [ws,cap,encodeTuple_cons,encodeTuple_nil];omega)]
  simp only [pre,run_seq,run_prim,Prim.apply]
  rw [run_frmL_full 4 _ [1,2] _ (by decide) (by decide) (by simp [ld,updApp,ws,cap];omega)]
  rw [run_frmL 41 _ [4,3] _ (by decide) (by decide) (by
    simp [ld,updApp,ws,cap,clrL,encodeTuple_cons,encodeTuple_nil];omega)]
  simp [ld,updApp,ws,clrL,AccumulatorBinding.publicWord]

def data {n : ℕ} (L E : ℕ) (x : List Bool) (a b c : (ZMod n)ˣ) (γ : ℤ) :=
  [toBits L (c : ZMod n).val,x,toBits L (a : ZMod n).val,toBits L (b : ZMod n).val,
    [decide (γ < 0)],toBits E γ.natAbs]

theorem finish_run {n : ℕ} (L E M : ℕ) (x : List Bool) (a b c : (ZMod n)ˣ) (γ : ℤ) (hx : x.length ≤ M) :
    (finish (cap L E M)).run (encodeTuple [encodeTuple (data L E x a b c γ),toBits L n]) =
      PMF.pure (AccumulatorRaw.word L E x a b c γ) := by
  let ds := data L E x a b c γ
  let ws := [encodeTuple ds,toBits L n]
  rw [finish,run_parseM _ (by unfold Reserved;decide) _ (postFlags ..).1 (postFlags ..).2 _ _ ws rfl
    (by simp [ds,data,ws,cap,encodeTuple_cons,encodeTuple_nil];omega)
    (by simp [ds,data,ws,cap,encodeTuple_cons,encodeTuple_nil];omega)]
  simp only [post,run_seq]
  rw [run_rdL (by decide : (1 : Fin 42) ≠ 39) _ [3,4,5,6,7,8] ds [] _ rfl (by decide) (by decide)
    (by simp [ds,data,cap];omega) (by simp [ws,ld,updApp]) (by simp [ws,ld,updApp])]
  rw [run_frmL 41 _ [4,2,3,5,6,7,8] _ (by decide) (by decide) (by simp [ds,ws,data,ld,updApp,cap];omega)]
  simp [AccumulatorRaw.word,AccumulatorRaw.fields,ds,ws,data,ld,updApp]

noncomputable def wrap (L E M : ℕ) (A : Machine) :=
  (start (cap L E M)).andThenLin ((Carry.onFirst A (cap L E M)).andThenLin (finish (cap L E M)))

def factor (L E M : ℕ) :=
  let N := cap L E M
  500000*formatCost N*(500000*Carry.onFirstFactor N*formatCost N)

theorem cost (L E M : ℕ) (A : Machine) : (wrap L E M A).cost ≤ factor L E M*A.cost := by
  have hi := (Machine.cost_andThenLin_le_mul (Carry.onFirst A (cap L E M)) (finish (cap L E M))).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Carry.cost_onFirst_le ..)) (finish_cost ..))
  exact (Machine.cost_andThenLin_le_mul ..).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (start_cost ..)) hi).trans_eq
    (by unfold factor;ring))

def wins {n : ℕ} (L E M : ℕ) (h : List Bool → ℕ) (g : (ZMod n)ˣ) (out : List Bool) : Prop :=
  ∃ (x : List Bool) (a b c : (ZMod n)ˣ) (γ : ℤ), x.length ≤ M ∧ γ.natAbs < 2^E ∧
    out = encodeTuple (data L E x a b c γ) ∧ a^(h x) = c ∧ b^(h x)*c^γ = g

theorem adapt (L E M : ℕ) (h : List Bool → ℕ) (A : Machine) (z : AccumulatorBinding.Instance L) :
    prob (A.run (AccumulatorBinding.publicWord z)) (wins L E M h z.2) ≤
      prob ((wrap L E M A).run (AccumulatorBinding.publicWord z)) (AccumulatorRaw.wins L E M h z.2) := by
  rw [wrap,Machine.run_andThenLin,start_run,PMF.pure_bind,Machine.run_andThenLin,
    SchnorrM.SchnorrImpl.frame_append,Carry.run_onFirst _ _ _ _ (by
      simp [cap,AccumulatorBinding.publicWord,encodeTuple_cons,encodeTuple_nil];omega),PMF.bind_map]
  apply HashSign.prob_le_bind
  intro out _ hw r hr
  obtain ⟨x,a,b,c,γ,hx,hγ,rfl,hm,hv⟩ := hw
  simp only [Function.comp_apply] at hr
  rw [← SchnorrM.SchnorrImpl.frame_append,finish_run L E M x a b c γ hx,PMF.support_pure,
    Set.mem_singleton_iff] at hr
  exact ⟨x,a,b,c,γ,hx,hγ,hr,hm,hv⟩

theorem average (L E M : ℕ) (h : List Bool → ℕ) (A : Machine) (law : PMF (AccumulatorBinding.Instance L)) :
    AccumulatorBinding.advantage law A (fun z => wins L E M h z.2) ≤
      AccumulatorBinding.advantage law (wrap L E M A) (fun z => AccumulatorRaw.wins L E M h z.2) := by
  unfold AccumulatorBinding.advantage prob
  apply ENNReal.toReal_mono (HashSign.outer_ne_top _ _)
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro z
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  exact (ENNReal.toReal_le_toReal (HashSign.outer_ne_top _ _) (HashSign.outer_ne_top _ _)).mp (adapt L E M h A z)

noncomputable def solver (L E P M : ℕ) (H A : Machine) := AccumulatorRaw.solver L E P M H (wrap L E M A)

def overhead (L E P M h : ℕ) := AccumulatorRaw.overhead L E P M h * factor L E M

theorem solver_cost (L E P M : ℕ) (H A : Machine) : (solver L E P M H A).cost ≤ overhead L E P M H.cost * A.cost :=
  (AccumulatorRaw.solver_cost ..).trans ((Nat.mul_le_mul_left _ (cost L E M A)).trans_eq (Nat.mul_assoc ..).symm)

theorem security (L E P M : ℕ) (h : List Bool → ℕ) (H A : Machine) (hh : AccumulatorRaw.HashSpec P M h H)
    (law : PMF (AccumulatorBinding.Instance L)) :
    AccumulatorBinding.advantage law A (fun z => wins L E M h z.2) ≤
      AccumulatorBinding.advantage law (solver L E P M H A) (fun z => AccumulatorBinding.root L P z.2) :=
  (average L E M h A law).trans (AccumulatorRaw.security L E P M h H _ hh law)

end Foundations.AccumulatorExternal
