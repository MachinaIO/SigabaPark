import Definitions.Def_Foundations_AccumulatorBinding

/-!
# Raw-message openings for the RSA accumulator (Boneh–Shoup §10.9, pp. 421–422)

The public modulus is echoed once in the opening. The first frame holds the
message; the remaining frames hold the modulus, commitment, membership witness,
nonmembership witness, sign and magnitude. A supplied hash evaluator acts on the
message frame. A bounded tape program builds all internal copies required by
the signed extractor. The commitment is checked by the game.
-/
namespace Foundations.AccumulatorRaw
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open GlueP GGMHM

def fields (x n c a b sign mag : List Bool) := [x,n,c,a,b,sign,mag]
def cap (L E P M : ℕ) := 20*(L+E+P+M+1)
def regs : List (Fin 42) := [1,2,3,4,5,6,7]

def core (L N : ℕ) : Prog 42 :=
  .prim (.copy 8 4) ⨾ .prim (.copy 9 2) ⨾ mvL 8 9 L ⨾
    frmL 10 N [8,6,4,2,5,7] ⨾ frmL 41 N [10,1]

theorem flags (L N : ℕ) : (core L N).LoopFree ∧ (core L N).CoinFree := by
  refine ⟨⟨trivial,trivial,lf_mvL ..,lf_frmL ..,lf_frmL ..⟩,?_⟩
  exact SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq rfl
    (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))))

noncomputable def format (L N : ℕ) := parseM regs (core L N) N N

def formatCost (L N : ℕ) := KM*(120*N+2*L+100)^2

theorem format_cost (L N : ℕ) : (format L N).cost ≤ formatCost L N := by
  apply (cost_parseM_le regs (flags L N).1 N N).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [core,pcount,pcount_mvL,pcount_frmL,regs]
  omega

def word {n : ℕ} (L E : ℕ) (x : List Bool) (a b c : (ZMod n)ˣ) (γ : ℤ) :=
  encodeTuple (fields x (toBits L n) (toBits L (c : ZMod n).val)
    (toBits L (a : ZMod n).val) (toBits L (b : ZMod n).val) [decide (γ < 0)] (toBits E γ.natAbs))

theorem formatted {n : ℕ} (L E P M p : ℕ) (a b c : (ZMod n)ˣ) (γ : ℤ) :
    (format L (cap L E P M)).run (word L E (toBits P p) a b c γ) =
      PMF.pure (AccumulatorBinding.opening L E P a b γ p) := by
  let N := cap L E P M
  let ws := fields (toBits P p) (toBits L n) (toBits L (c : ZMod n).val)
    (toBits L (a : ZMod n).val) (toBits L (b : ZMod n).val) [decide (γ < 0)] (toBits E γ.natAbs)
  have lens : ∀ w ∈ ws, w.length < N := by simp [ws,fields,N,cap]; omega
  have len : (encodeTuple ws).length ≤ N := by
    simp [ws,fields,N,cap,encodeTuple_cons,encodeTuple_nil]; omega
  change (parseM regs (core L N) N N).run (encodeTuple ws) = _
  rw [run_parseM regs (by unfold regs Reserved; decide) _ (flags ..).1 (flags ..).2 N N ws rfl lens len]
  congr 1
  simp only [core,run_seq,run_prim,Prim.apply,run_mvL (by decide : (8 : Fin 42) ≠ 9)]
  rw [run_frmL_full 10 N [8,6,4,2,5,7] _ (by decide) (by decide) (by
    simp [ld,updApp,regs,ws,fields,Function.update_apply,N,cap]; omega)]
  rw [run_frmL 41 N [10,1] _ (by decide) (by decide) (by
    simp [ld,updApp,clrL,regs,ws,fields,Function.update_apply,N,cap,encodeTuple_cons,encodeTuple_nil]; omega)]
  simp [ld,updApp,clrL,regs,ws,fields,Function.update_apply,AccumulatorBinding.opening,
    AccumulatorSignedPower.input,AccumulatorSignedPower.rest,encodeTuple_cons,encodeTuple_nil,
    List.take_of_length_le]

noncomputable def adapter (L E P M : ℕ) (H : Machine) :=
  (Carry.onFirst H (cap L E P M)).andThenLin (format L (cap L E P M))

def adapterCost (L E P M h : ℕ) :=
  500000 * (Carry.onFirstFactor (cap L E P M) * h) * formatCost L (cap L E P M)

theorem adapter_cost (L E P M : ℕ) (H : Machine) :
    (adapter L E P M H).cost ≤ adapterCost L E P M H.cost :=
  (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Carry.cost_onFirst_le ..)) (format_cost ..))

theorem adapt {n : ℕ} (L E P M : ℕ) (H : Machine) (x : List Bool) (p : ℕ)
    (hx : x.length ≤ M) (h : H.run x = PMF.pure (toBits P p)) (a b c : (ZMod n)ˣ) (γ : ℤ) :
    (adapter L E P M H).run (word L E x a b c γ) =
      PMF.pure (AccumulatorBinding.opening L E P a b γ p) := by
  let tail := [toBits L n,toBits L (c : ZMod n).val,toBits L (a : ZMod n).val,
    toBits L (b : ZMod n).val,[decide (γ < 0)],toBits E γ.natAbs]
  have eqw (z : List Bool) : word L E z a b c γ = MultiTapeTM.frame z ++ encodeTuple tail :=
    SchnorrM.SchnorrImpl.frame_append z tail
  rw [adapter, Machine.run_andThenLin, eqw, Carry.run_onFirst _ _ _ _ (by
    simp [tail,cap,encodeTuple_cons,encodeTuple_nil]; omega),h,PMF.pure_map,PMF.pure_bind,← eqw]
  exact formatted L E P M p a b c γ


/-- An accepting opening contains a bounded message and a commitment with both
verifier equations. The game evaluates the public hash on that same message. -/
def wins {n : ℕ} (L E M : ℕ) (h : List Bool → ℕ) (g : (ZMod n)ˣ) (out : List Bool) : Prop :=
  ∃ (x : List Bool) (a b c : (ZMod n)ˣ) (γ : ℤ), x.length ≤ M ∧ γ.natAbs < 2^E ∧
    out = word L E x a b c γ ∧ a^(h x) = c ∧ b^(h x)*c^γ = g

def HashSpec (P M : ℕ) (h : List Bool → ℕ) (H : Machine) : Prop :=
  ∀ x : List Bool, x.length ≤ M → (h x).Prime ∧ h x < 2^P ∧ H.run x = PMF.pure (toBits P (h x))

noncomputable def label (L E P M : ℕ) (H A : Machine) := A.andThenLin (adapter L E P M H)

noncomputable def solver (L E P M : ℕ) (H A : Machine) :=
  AccumulatorBinding.reduce L E P (label L E P M H A)

def overhead (L E P M h : ℕ) := AccumulatorBinding.factor L E P * (500000 * adapterCost L E P M h)

theorem solver_cost (L E P M : ℕ) (H A : Machine) :
    (solver L E P M H A).cost ≤ overhead L E P M H.cost * A.cost := by
  have hc := (Machine.cost_andThenLin_le_mul A (adapter L E P M H)).trans
    (Nat.mul_le_mul_left _ (adapter_cost L E P M H))
  exact (AccumulatorBinding.reduce_cost ..).trans ((Nat.mul_le_mul_left _ hc).trans_eq
    (by unfold overhead; ring))

theorem labelling (L E P M : ℕ) (h : List Bool → ℕ) (H A : Machine) (hh : HashSpec P M h H)
    (law : PMF (AccumulatorBinding.Instance L)) :
    AccumulatorBinding.advantage law A (fun z => wins L E M h z.2) ≤
      AccumulatorBinding.advantage law (label L E P M H A) (fun z => AccumulatorBinding.doubleOpen L E P z.2) := by
  unfold AccumulatorBinding.advantage prob
  apply ENNReal.toReal_mono (HashSign.outer_ne_top _ _)
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro z
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  apply (ENNReal.toReal_le_toReal (HashSign.outer_ne_top _ _) (HashSign.outer_ne_top _ _)).mp
  change prob (A.run _) (wins L E M h z.2) ≤ prob ((label L E P M H A).run _) _
  rw [label, Machine.run_andThenLin]
  apply HashSign.prob_le_bind
  intro out _ hw r hr
  obtain ⟨x,a,b,c,γ,hx,hγ,rfl,hm,hv⟩ := hw
  obtain ⟨hp,hw,he⟩ := hh x hx
  rw [adapt L E P M H x (h x) hx he a b c γ, PMF.support_pure, Set.mem_singleton_iff] at hr
  exact ⟨a,b,c,γ,h x,hγ,hw,hp,hr,hm,hv⟩

theorem security (L E P M : ℕ) (h : List Bool → ℕ) (H A : Machine) (hh : HashSpec P M h H)
    (law : PMF (AccumulatorBinding.Instance L)) :
    AccumulatorBinding.advantage law A (fun z => wins L E M h z.2) ≤
      AccumulatorBinding.advantage law (solver L E P M H A) (fun z => AccumulatorBinding.root L P z.2) :=
  (labelling L E P M h H A hh law).trans (AccumulatorBinding.average ..)

end Foundations.AccumulatorRaw
