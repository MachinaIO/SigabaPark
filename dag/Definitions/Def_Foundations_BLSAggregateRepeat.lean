import Definitions.Def_Foundations_BLSAggregateAdaptiveFold
import Definitions.Def_Foundations_Impl_GGM_HMain

/-! # Shared program for probabilistic bounded-length aggregate row iteration -/
namespace Foundations.BLSAggregateRepeat
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ShamirRoot
abbrev W := List Bool
def wrap (w : W) := encodeTuple [w]
noncomputable def machine (round : Machine) (cap n : ℕ) :=
  let R := GGMHM.idM (2*cap+1)
  MLoop.loopMachine round R R (2*cap+1) n
noncomputable def rounds {α : Type} (f : α → PMF α) : ℕ → α → PMF α
  | 0, a => PMF.pure a
  | n+1, a => (f a).bind (rounds f n)
theorem law {α : Type} (round : Machine) (cap n : ℕ) (E : α → W) (f : α → PMF α)
    (valid : ℕ → α → Prop) (bounded : ∀ j a, valid j a → (E a).length≤cap)
    (realize : ∀ j a, valid (j+1) a → round.run (E a) = (f a).map E)
    (preserve : ∀ j a, valid (j+1) a → ∀ v∈(f a).support,valid j v)
    (a : α) (ha : valid n a) :
    (machine round cap n).run (wrap (E a))=(rounds f n a).map (fun b => wrap (E b)) := by
  let step := fun x : W => (round.run (StreamCipher.dec1 x)).map wrap
  let Inv := fun j (x : W) => ∃ v, valid j v ∧ x=wrap (E v)
  have width (j v) (h : valid j v) : (wrap (E v)).length≤2*cap+1 := by
    have := bounded j v h
    simp only [wrap,encodeTuple_single,length_frame];omega
  have st (j v) (h : valid (j+1) v) :
      step (wrap (E v))=(f v).map (fun y => wrap (E y)) := by
    simp only [step,wrap,encodeTuple_single,ElGamalM.dec1_frame,realize j v h,PMF.map_comp,Function.comp_def]
  have hr (j : ℕ) (x : W) (hx : Inv (j+1) x) : ∃ u rest,x=MultiTapeTM.frame u++rest ∧
      ((round.run u).bind fun w => (GGMHM.idM (2*cap+1)).run (MultiTapeTM.frame w++rest))=step x := by
    obtain ⟨v,h,rfl⟩ := hx
    refine ⟨E v,[],by simp [wrap,encodeTuple_single],?_⟩
    rw [realize j v h,PMF.bind_map,st j v h,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    simpa only [Function.comp_apply,List.append_nil,wrap,encodeTuple_single] using
      GGMHM.run_idM _ _ (width j y (preserve j v h y hy))
  have hi (j : ℕ) (x : W) (hx : Inv (j+1) x) (y : W) (hy : y∈(step x).support) : Inv j y := by
    obtain ⟨v,h,rfl⟩ := hx
    rw [st j v h,PMF.mem_support_map_iff] at hy
    obtain ⟨b,hb,rfl⟩ := hy
    exact ⟨b,preserve j v h b hb,rfl⟩
  have iter (k : ℕ) (v : α) (h : valid k v) :
      Iterate.kpow step k (wrap (E v)) = (rounds f k v).map (fun y => wrap (E y)) := by
    induction k generalizing v with
    | zero => simp [Iterate.kpow,rounds]
    | succ k ih =>
      change (step (wrap (E v))).bind _=_
      rw [st k v h,PMF.bind_map,rounds,PMF.map_bind]
      apply Probability.PMF.bind_congr_on_support
      intro b hb
      exact ih b (preserve k v h b hb)
  have closed (k : ℕ) (v : α) (h : valid k v) : ∀ y∈(rounds f k v).support,valid 0 y := by
    induction k generalizing v with
    | zero => simpa [rounds] using h
    | succ k ih =>
      intro y hy
      obtain ⟨b,hb,hy⟩ := (PMF.mem_support_bind_iff ..).mp hy
      exact ih b (preserve k v h b hb) y hy
  rw [machine,MLoop.run_loopMachine step Inv hr hi _ _ _ (show Inv n (wrap (E a)) from ⟨a,ha,rfl⟩) (width n a ha),iter n a ha,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  exact GGMHM.run_idM _ _ (width 0 y (closed n a ha y hy))

theorem uniform : ∃ K d : ℕ, ∀ (round : Machine) cap n,
    (machine round cap n).cost≤K*(round.cost+cap+n+1)^d := by
  refine ⟨GGMHM.KL*(2*GGMHM.KM*9+4)^8,22,?_⟩
  intro round cap n
  let X := round.cost+cap+n+1
  have hx : 1≤X := by dsimp [X];omega
  have hc : 2*cap+1+2≤3*X := by dsimp [X];omega
  have hid := (GGMHM.cost_idM_le (2*cap+1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2))
  have hx2 : X≤X^2 := Nat.le_self_pow (by decide) _
  have hlin : 2*cap+1+n+1≤4*X := by dsimp [X];omega
  have htot : 2*cap+1+n+(GGMHM.idM (2*cap+1)).cost+(GGMHM.idM (2*cap+1)).cost+1≤(2*GGMHM.KM*9+4)*X^2 := by
    calc _ ≤ 4*X + 2*(GGMHM.KM*(3*X)^2) := by omega
         _ ≤ 4*X^2 + 2*(GGMHM.KM*(3*X)^2) := by gcongr
         _ = _ := by ring
  have hr : round.cost≤X := by dsimp [X];omega
  exact (MLoop.cost_loopMachine_le_pow ..).trans (calc
    _ ≤ (GGMHM.KL*((2*GGMHM.KM*9+4)*X^2)^8)*X^6 :=
      Nat.mul_le_mul ((GGMHM.loopC_le ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htot 8))) (Nat.pow_le_pow_left hr 6)
    _ = _ := by
      have algebra (k m x : ℕ) : k*(m*x^2)^8*x^6=k*m^8*x^22 := by ring
      exact algebra _ _ X)
end Foundations.BLSAggregateRepeat
