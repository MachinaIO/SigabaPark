import Definitions.Def_Foundations_CramerShoup_RedExchangeRoutine

/-! # Uniform resource estimates for both kinds of query routine

A single bound on the two local machines, working words and program clocks
controls the complete forwarding overhead. The source adversary enters the
cost through one final multiplicative factor.
-/
namespace Foundations.CSM.RedJointCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM
variable (C : CramerShoup.Comp)

theorem counts (lim : ℕ) : pcount (CommitQuery.before C lim).block.prog ≤ 64*(nn C+1) ∧
    pcount (CommitQuery.after C).block.prog ≤ 64*(nn C+1) := by
  have h (r : Move (nn C)) (hr : r.block.weight ≤ 64) : pcount r.block.prog ≤ 64*(nn C+1) :=
    r.block.count.trans (Nat.mul_le_mul_right _ hr)
  constructor <;> apply h <;> simp only [CommitQuery.before,CommitQuery.after,Move.seq,Move.write,
    Move.copy,Move.literal,Move.takeWord,Move.clear,Move.read,Route.seq,Route.write,Route.clear,
    Route.read,Route.copy,Route.literal] <;> decide

theorem exchange_states {ops : ℕ} (op : Fin ops) (Mc M N : Machine) (hm : M.tapes ≤ Mc.tapes)
    (hn : N.tapes ≤ Mc.tapes) (L lim B : ℕ) (init : Bool) :
    Fintype.card (ExchangeRoutine.routine C op Mc M N hm hn L lim B init).State ≤
      2*L+22+240*(64*(nn C+1))+machStates M+machStates N := by
  unfold ExchangeRoutine.routine ExchangeRoutine.engine ExchangeRoutine.mid CommitQuery.exchange ExchangeRoutine.finish
  rw [states_fwdF,Nat.card_sum,natCard_takePhase,Nat.card_sum,natCard_prog,Nat.card_sum,natCard_machPhase,
    Nat.card_sum,Nat.card_sum,natCard_prog,Nat.card_sum,natCard_queryPhase,natCard_prog,
    Nat.card_sum,natCard_machPhase,natCard_prog]
  have a := LocalRoutine.counts C init
  have b := counts C lim
  have d (r : Move (nn C)) := ElGamalE.size_le_pcount _ r.block.loops
  have := d (LocalRoutine.load C init); have := d (LocalRoutine.store C init)
  have := d (CommitQuery.before C lim); have := d (CommitQuery.after C)
  omega

theorem exchange_clock (M N : Machine) (L lim B : ℕ) (init : Bool) :
    let n := 64*(nn C+1)
    ExchangeRoutine.clock C M N L lim B init ≤ takeTime L + 4*(n*(2*(B+n)+5)) +
      queryTime (nn C) (CommitQuery.limit C lim) + 30*M.cost^2+30*N.cost^2 := by
  intro n
  have a := LocalRoutine.counts C init
  have b := counts C lim
  have work (r : Move (nn C)) (h : pcount r.block.prog ≤ n) :
      timeBoundT r.block.prog (fun _ => B) ≤ n*(2*(B+n)+5) :=
    (timeBoundT_le_pcount _ r.block.loops _ (fun _ => le_rfl)).trans (Nat.mul_le_mul h (by omega))
  have := work _ a.1; have := work _ a.2; have := work _ b.1; have := work _ b.2
  have := EtMR.machTime_le M; have := EtMR.machTime_le N
  unfold ExchangeRoutine.clock CommitQuery.clock ExchangeRoutine.finishTime
  omega

private theorem arithmetic (Y L B lim : ℕ) (hY : 1 ≤ Y) (hn : nn C ≤ Y) (hL : L ≤ Y) (hB : B ≤ Y) :
    let n := 64*(nn C+1)
    takeTime L + 4*(n*(2*(B+n)+5)) + queryTime (nn C) (CommitQuery.limit C lim)
      + 30*Y^2+30*Y^2 ≤ 1000000*Y^2 ∧
    2*L+22+240*n+20*Y^2+20*Y^2 ≤ 1000000*Y^2 := by
  intro n
  have hk : CommitQuery.limit C lim ≤ nn C := Nat.min_le_right ..
  have hs : n ≤ 128*Y := by dsimp [n]; omega
  have hf : 2*(B+n)+5 ≤ 263*Y := by omega
  have hw := Nat.mul_le_mul hs hf
  unfold takeTime queryTime
  constructor <;> nlinarith [Nat.one_le_pow 2 Y hY,Nat.pow_le_pow_right hY (by decide : 1 ≤ 2)]

theorem local_bound (ops : ℕ) (Mc M : Machine) (h : M.tapes ≤ Mc.tapes) (L B Y : ℕ) (init : Bool)
    (hY : 1 ≤ Y) (hn : nn C ≤ Y) (hL : L ≤ Y) (hB : B ≤ Y) (hm : M.cost ≤ Y) :
    let R := LocalRoutine.routine C ops Mc M h L B init
    R.time ≤ 1000000*Y^2 ∧ Fintype.card R.State ≤ 1000000*Y^2 := by
  dsimp only
  have ar := arithmetic C Y L B 0 hY hn hL hB
  have hst := (machStates_le M).trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hm 2))
  have ht := Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left hm 2)
  exact ⟨(LocalRoutine.clock_bound C M L B init).trans (by omega),
    (LocalRoutine.states_bound C ops Mc M h L B init).trans (by omega)⟩

theorem exchange {ops : ℕ} (op : Fin ops) (Mc M N : Machine) (h : M.tapes ≤ Mc.tapes)
    (h' : N.tapes ≤ Mc.tapes) (L lim B Y : ℕ) (init : Bool)
    (hY : 1 ≤ Y) (hn : nn C ≤ Y) (hL : L ≤ Y) (hB : B ≤ Y) (hm : M.cost ≤ Y) (hm' : N.cost ≤ Y) :
    let R := ExchangeRoutine.routine C op Mc M N h h' L lim B init
    R.time ≤ 1000000*Y^2 ∧ Fintype.card R.State ≤ 1000000*Y^2 := by
  dsimp only
  have ar := arithmetic C Y L B lim hY hn hL hB
  have ms (A : Machine) (ha : A.cost ≤ Y) := (machStates_le A).trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left ha 2))
  have := ms M hm; have := ms N hm'
  have := Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left hm 2)
  have := Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left hm' 2)
  exact ⟨(exchange_clock C M N L lim B init).trans (by omega),
    (exchange_states C op Mc M N h h' L lim B init).trans (by omega)⟩

def factor (ops : ℕ) := HashSignS.factK 4 ops (3^45+4000000)

theorem factor_le {ops k : ℕ} (H : Fin 4 → Relay.FwdRoutine (42+mTapes (HashSignS.padM k)+3) ops)
    (Q L Y : ℕ) (hY : 1 ≤ Y) (hk : 3^k ≤ Y) (hs : ∀ o, Fintype.card (H o).State ≤ 1000000*Y^2)
    (hc : Q ≤ 1000000*Y^2) (hl : L ≤ Y) :
    InlineFwd.fwdFactor0 H Q L 0 * InlineFwd.wsFactor 0 ≤ factor ops * Y^20 := by
  have h24 : Y^2 ≤ Y^4 := Nat.pow_le_pow_right hY (by decide)
  have h14 : Y ≤ Y^4 := by simpa using (Nat.pow_le_pow_right hY (by decide : 1 ≤ 4))
  have ht : 3^(42+mTapes (HashSignS.padM k)) ≤ 3^45*Y^2 := by
    change 3^(42+(k+k+1+2)) ≤ _
    rw [show 42+(k+k+1+2) = 45+k+k by omega,pow_add,pow_add]
    calc 3^45 * 3^k * 3^k ≤ 3^45*Y*Y := Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hk
         _ = _ := by ring
  apply HashSignS.factor_gen _ _ _ _ _ _ hY
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun (o : Fin 4) _ => hs o)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
    exact hh.trans (by have := Nat.mul_le_mul_left 4000000 h24; nlinarith)
  · exact hc.trans ((Nat.mul_le_mul_left 1000000 h24).trans (Nat.mul_le_mul_right _ (by omega)))
  · exact h14.trans' hl |>.trans (Nat.le_mul_of_pos_left _ (by positivity))
  · omega
  · exact ht.trans ((Nat.mul_le_mul_left _ h24).trans (Nat.mul_le_mul_right _ (by omega)))

def factorFor (channels ops : ℕ) := HashSignS.factK channels ops (3^45+(channels+1)*1000000)

theorem factorFor_le {channels ops k : ℕ} (H : Fin channels → Relay.FwdRoutine (42+mTapes (HashSignS.padM k)+3) ops)
    (Q L Y : ℕ) (hY : 1 ≤ Y) (hk : 3^k ≤ Y) (hs : ∀ o, Fintype.card (H o).State ≤ 1000000*Y^2)
    (hc : Q ≤ 1000000*Y^2) (hl : L ≤ Y) :
    InlineFwd.fwdFactor0 H Q L 0 * InlineFwd.wsFactor 0 ≤ factorFor channels ops * Y^20 := by
  have h24 : Y^2 ≤ Y^4 := Nat.pow_le_pow_right hY (by decide)
  have h14 : Y ≤ Y^4 := by simpa using (Nat.pow_le_pow_right hY (by decide : 1 ≤ 4))
  have ht : 3^(42+mTapes (HashSignS.padM k)) ≤ 3^45*Y^2 := by
    change 3^(42+(k+k+1+2)) ≤ _
    rw [show 42+(k+k+1+2) = 45+k+k by omega,pow_add,pow_add]
    calc 3^45 * 3^k * 3^k ≤ 3^45*Y*Y := Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hk
         _ = _ := by ring
  apply HashSignS.factor_gen _ _ _ _ _ _ hY
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun (o : Fin channels) _ => hs o)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
    exact hh.trans ((by ring_nf; omega : channels * (1000000*Y^2) ≤ (channels*1000000)*Y^2) |>.trans ((Nat.mul_le_mul_left _ h24).trans (Nat.mul_le_mul_right _ (by omega))))
  · exact hc.trans ((Nat.mul_le_mul_left 1000000 h24).trans (Nat.mul_le_mul_right _ (by omega)))
  · exact h14.trans' hl |>.trans (Nat.le_mul_of_pos_left _ (by positivity))
  · omega
  · exact ht.trans ((Nat.mul_le_mul_left _ h24).trans (Nat.mul_le_mul_right _ (by omega)))

theorem wrapper {ops k : ℕ} (H : Fin 4 → Relay.FwdRoutine (42+mTapes (HashSignS.padM k)+3) ops)
    (Q L Y t N : ℕ) (hY : 1 ≤ Y) (hk : 3^k ≤ Y) (hs : ∀ o, Fintype.card (H o).State ≤ 1000000*Y^2)
    (hc : Q ≤ 1000000*Y^2) (hl : L ≤ Y) (hN : N ≤ Nb C) (A : Machine 2) :
    (RedInline.machine C N A H Q L []).cost ≤ factor ops*Y^20 * (1000000000000000*X C t^3)*A.cost := by
  have hf := factor_le H Q L Y hY hk hs hc hl
  have hD : (redDriver C N A).cost ≤ 1000000000000000 * X C t^3 * A.cost := by
    have hx := one_le_X C t; have hn := Nb_le C t
    have hv : redViewLen C ≤ Nb C := by unfold redViewLen Nb Sz; omega
    apply (cost_redDriver C N A).trans; apply Nat.mul_le_mul_right
    unfold InSubmit.subFactor QFetchU.factor
    have h0 : 2*N+39 ≤ 10000*X C t := by omega
    have h1 : 0+redViewLen C+3 ≤ 10000*X C t := by omega
    have h2 : 7+(0+redViewLen C+3) ≤ 10000*X C t := by omega
    have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) h2
    have hx2 : 1 ≤ X C t^2 := Nat.one_le_pow _ _ hx
    have hg : 0+2+3*(0+redViewLen C+3)*(7+(0+redViewLen C+3)) ≤ 300000002*X C t^2 := by nlinarith
    exact (Nat.mul_le_mul h0 hg).trans (by have := Nat.one_le_pow 3 _ hx; nlinarith)
  exact (InlineFwd.cost_fwdMachine_le H (redDriver C N A) [] Q L).trans
    ((Nat.mul_le_mul hf hD).trans_eq (by ring))

end Foundations.CSM.RedJointCost
