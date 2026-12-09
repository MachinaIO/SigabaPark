import CslibFrontier.Languages.Probabilistic.RandomPermutation
import CslibFrontier.Crypto.Computational.GenericGroup.Basic
import Definitions.Def_Foundations_NumberKit
import CslibFrontier.Probability.PMF.Uniform

namespace Foundations.CounterOTP
open Cslib Cslib.Probability

/-- Before asking for the next honest transcript all unsuccessful replies are the
same. Thus a deterministic strategy fixes a list of guesses for this counter and
either stops or requests the token and chooses its next strategy from that token. -/
inductive Policy (Y : Type)
  | stop (guesses : List Y)
  | listen (guesses : List Y) (next : Y → Policy Y)

inductive Budget {Y : Type} : Policy Y → ℕ → ℕ → Prop
  | stop (gs : List Y) (l b : ℕ) (fits : gs.length ≤ b) : Budget (.stop gs) l b
  | listen (gs : List Y) (k : Y → Policy Y) (l b : ℕ) (fits : gs.length ≤ b)
      (rest : ∀ y, Budget (k y) l (b-gs.length)) : Budget (.listen gs k) (l+1) b

variable {Y : Type} [DecidableEq Y]
def play (f : ℕ → Y) (i : ℕ) : Policy Y → Bool
  | .stop gs => decide (f i ∈ gs)
  | .listen gs k => decide (f i ∈ gs) || play f (i+1) (k (f i))

def wrapped {N : ℕ} (hn : 0<N) (f : Fin N → Y) (i : ℕ) : Y :=
  f ⟨i%N,Nat.mod_lt _ hn⟩

noncomputable def game {N : ℕ} (hn : 0<N) (μ : PMF (Fin N → Y)) (coins : PMF (Policy Y)) :=
  coins.bind fun P => μ.map fun f => play (wrapped hn f) 0 P

def prefixPlay : {n : ℕ} → (Fin n → Y) → Policy Y → Bool
  | 0,_,_ => false
  | _+1,f,.stop gs => decide (f 0 ∈ gs)
  | _+1,f,.listen gs k => decide (f 0 ∈ gs) || prefixPlay (fun i => f i.succ) (k (f 0))

theorem prefix_agrees {P : Policy Y} {l b : ℕ} (limit : Budget P l b)
    (f : ℕ → Y) (i n : ℕ) (cap : l<n) :
    play f i P = prefixPlay (fun j : Fin n => f (i+j.val)) P := by
  induction limit generalizing i n with
  | stop gs l b fits =>
    cases n with
    | zero => omega
    | succ n => simp [play,prefixPlay]
  | listen gs k l b fits rest ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [play,prefixPlay,Fin.val_zero,Nat.add_zero]
      rw [ih (f i) (i+1) n (by omega)]
      congr 2; funext j; simp [Fin.val_succ]; congr 1; omega

variable [Fintype Y] [Nonempty Y]

private theorem unif_cons (n : ℕ) : PMF.uniformOfFintype (Fin (n+1) → Y) =
    (PMF.uniformOfFintype Y).bind fun y =>
      (PMF.uniformOfFintype (Fin n → Y)).map (Fin.cons y) := by
  rw [← PMF.uniformOfFintype_map_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Y)),
    ← PMF.uniformOfFintype_prod, PMF.map_bind]
  congr 1; funext y
  rw [PMF.map_comp];rfl

private theorem event_bound (μ : PMF Y) (E : Y → Bool) (K : Y → PMF Bool) (δ : ENNReal)
    (h : ∀ y, K y true ≤ δ) :
    (μ.bind (fun y => (K y).map fun t => E y || t)) true ≤ μ.map E true + δ := by
  classical
  rw [PMF.bind_apply,PMF.map_apply]
  calc
    _ ≤ ∑' y, ((if true = E y then μ y else 0) + μ y * δ) := by
      apply tsum_le_tsum;intro y
      cases he : E y with
      | false => simpa [he,PMF.map_id] using mul_le_mul_right (h y) (μ y)
      | true =>
        have tot : K y true + K y false = 1 := by simpa [tsum_fintype,add_comm] using (K y).tsum_coe
        simp [he,tot]
    _ = _ := by rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]; congr 1; apply tsum_congr; intro y; by_cases h : true=E y <;> simp [h]

private theorem hits (gs : List Y) :
    ((PMF.uniformOfFintype Y).map (fun y => decide (y∈gs))) true ≤ gs.length / (Fintype.card Y : ENNReal) := by
  classical
  rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFintype]
  have he : (Finset.univ.filter fun y : Y => y ∈ (fun y => decide (y ∈ gs)) ⁻¹' ({true} : Set Bool)) = gs.toFinset := by ext; simp
  rw [he]; exact ENNReal.div_le_div_right (by exact_mod_cast List.toFinset_card_le gs) _

theorem ideal_policy {P : Policy Y} {l b : ℕ} (h : Budget P l b) (n : ℕ) (cap : l<n) :
    ((PMF.uniformOfFintype (Fin n → Y)).map fun f => prefixPlay f P) true ≤
      b / (Fintype.card Y : ENNReal) := by
  classical
  induction h generalizing n with
  | stop gs l b fits =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [unif_cons,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def,prefixPlay,Fin.cons_zero]
    have const (a : Y) : (PMF.uniformOfFintype (Fin n → Y)).map (fun _ => decide (a∈gs)) = PMF.pure (decide (a∈gs)) :=
      PMF.map_const _ _
    simp_rw [const]
    change ((PMF.uniformOfFintype Y).map _) true ≤ _
    exact (hits gs).trans (ENNReal.div_le_div_right (by exact_mod_cast fits) _)
  | listen gs k l b fits rest ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    let μ := PMF.uniformOfFintype (Fin n → Y)
    let K (y : Y) := μ.map (fun f => prefixPlay f (k y))
    have he : ((PMF.uniformOfFintype (Fin (n+1) → Y)).map fun f => prefixPlay f (.listen gs k)) =
        (PMF.uniformOfFintype Y).bind fun y => (K y).map (fun t => decide (y∈gs) || t) := by
      rw [unif_cons,PMF.map_bind];congr 1;funext y
      simp [K,μ,PMF.map_comp,Function.comp_def,prefixPlay]
    rw [he]
    apply (event_bound _ _ _ (((b-gs.length:ℕ):ENNReal)/Fintype.card Y)
      (fun y => ih y n (by omega))).trans
    calc _ ≤ gs.length / (Fintype.card Y : ENNReal) + ((b-gs.length:ℕ):ENNReal)/Fintype.card Y := add_le_add (hits gs) le_rfl
         _ = _ := by rw [← ENNReal.add_div,← Nat.cast_add,Nat.add_sub_of_le fits]

theorem ideal_game {N l b : ℕ} (hn : 0<N) (coins : PMF (Policy Y))
    (h : ∀ P∈coins.support, Budget P l b) (cap : l<N) :
    game hn (PMF.uniformOfFintype (Fin N → Y)) coins true ≤ b / (Fintype.card Y : ENNReal) := by
  unfold game;rw [PMF.bind_apply]
  calc _ ≤ ∑' P, coins P * (b / (Fintype.card Y : ENNReal)) := by
         apply tsum_le_tsum;intro P
         by_cases hp : P∈coins.support
         · apply mul_le_mul_right
           have eq (f : Fin N → Y) : play (wrapped hn f) 0 P = prefixPlay f P := by
             simpa [wrapped,Nat.mod_eq_of_lt] using prefix_agrees (h P hp) (wrapped hn f) 0 N cap
           simpa only [eq] using ideal_policy (h P hp) N cap
         · simp [(PMF.apply_eq_zero_iff ..).mpr hp]
       _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

def distinguish {N : ℕ} (hn : 0<N) (i : ℕ) : Policy Y → OracleComp (fun _ : Fin N => Y) Bool
  | .stop gs => do return decide ((← OracleComp.query ⟨i%N,Nat.mod_lt _ hn⟩) ∈ gs)
  | .listen gs k => do
    let y ← OracleComp.query ⟨i%N,Nat.mod_lt _ hn⟩
    if y∈gs then return true else distinguish hn (i+1) (k y)

theorem distinguish_law {N : ℕ} (hn : 0<N) (f : Fin N → Y) (i : ℕ) (P : Policy Y) :
    OracleComp.interpret (fun j => PMF.pure (f j)) (distinguish hn i P) =
      PMF.pure (play (wrapped hn f) i P) := by
  induction P generalizing i with
  | stop gs => simp [distinguish,play,wrapped]; congr 2
  | listen gs k ih =>
    simp only [distinguish,OracleComp.interpret_bind,OracleComp.interpret_query,PMF.monad_bind_eq_bind,PMF.pure_bind]
    split <;> rename_i h
    · simp [play,wrapped,h]
    · simp [play,wrapped,h,ih]

theorem distinguish_cost {N l b : ℕ} (hn : 0<N) {P : Policy Y} (limit : Budget P l b) (i : ℕ) :
    (distinguish hn i P).IsQueryBounded (l+1) := by
  induction limit generalizing i with
  | stop gs l b fits => exact .liftBind _ _ _ (fun _ => .pure _ _)
  | listen gs k l b fits rest ih =>
    apply OracleComp.IsCostBounded.liftBind
    intro y; split
    · exact .pure _ _
    · exact ih y _

noncomputable def oracleWin {N : ℕ} (μ : PMF (Fin N → Y))
    (D : OracleComp (fun _ : Fin N => Y) Bool) :=
  μ.bind fun f => OracleComp.interpret (fun j => PMF.pure (f j)) D

theorem keyed_bound {N l b : ℕ} (hn : 0<N) (coins : PMF (Policy Y))
    (bounded : ∀ P∈coins.support, Budget P l b) (cap : l<N)
    (μ : PMF (Fin N → Y)) (ε : ENNReal)
    (prf : ∀ D : OracleComp (fun _ : Fin N => Y) Bool, D.IsQueryBounded (l+1) →
      oracleWin μ D true ≤ oracleWin (PMF.uniformOfFintype (Fin N → Y)) D true + ε) :
    game hn μ coins true ≤ b / (Fintype.card Y : ENNReal) + ε := by
  have each (P : Policy Y) (hP : Budget P l b) :
      (μ.map fun f => play (wrapped hn f) 0 P) true ≤ b / (Fintype.card Y : ENNReal)+ ε := by
    have hd := prf (distinguish hn 0 P) (distinguish_cost hn hP 0)
    simp only [oracleWin,distinguish_law] at hd
    change (μ.map _) true ≤ ((PMF.uniformOfFintype (Fin N → Y)).map _) true+ε at hd
    apply hd.trans;apply add_le_add_left
    have eq (f : Fin N → Y) : play (wrapped hn f) 0 P = prefixPlay f P := by
      simpa [wrapped,Nat.mod_eq_of_lt] using prefix_agrees hP (wrapped hn f) 0 N cap
    simpa only [eq] using ideal_policy hP N cap
  unfold game; rw [PMF.bind_apply]
  calc _ ≤ ∑' P, coins P * (b / (Fintype.card Y : ENNReal) + ε) := by
         apply tsum_le_tsum;intro P
         by_cases h : P∈coins.support
         · exact mul_le_mul_right (each P (bounded P h)) _
         · simp [(PMF.apply_eq_zero_iff ..).mpr h]
       _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
end Foundations.CounterOTP
