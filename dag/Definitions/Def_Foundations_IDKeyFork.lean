import Definitions.Def_Foundations_IDFullFork
/-! # Full repeated identification advantage over generated keys
Forking is applied after jointly sampling the key, all private attacker bits
and honest transcript vector. Thus the square is on the actual average
success probability of the four-channel game. -/
namespace Foundations.IDKeyFork
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork
abbrev Seed := W × IDFullFork.Seed
noncomputable def seeds (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) : PMF Seed :=
  (ID.gen p I).bind fun k => (IDFullFork.seeds A (IDTranscript.transcript p I k.1 k.2)).map (k.1,·)
noncomputable def play {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params) (y : W → R.Y)
    (A : Machine 4) (keep : W → W → W) (s : Seed) (v : Fin r → C p.chalLen) :=
  IDFullFork.play R p J (y s.1) A (IDRelayGame.input d s.1) (keep s.1) s.2 v
theorem coupled {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params) (I : Impl ID.sig)
    (y : W → R.Y) (keep : W → W → W)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (A : Machine 4) :
    (IDRepeatedHost.real r d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome)=
      Forking.accept (seeds d I A) (play (r:=r) R p J d y A keep) := by
  unfold IDRepeatedHost.real seeds Forking.accept
  simp only [Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.map_bind,PMF.bind_bind,PMF.bind_map,Function.comp_apply]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  exact IDFullFork.coupled R p J (y k.1) d I k.1 k.2 (keep k.1) (laws k hk) A _
open Classical in
theorem security {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (d : ID.Params) (I : Impl ID.sig) (y : W → R.Y) (keep : W → W → W)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (A : Machine 4) :
    let ε := (((IDRepeatedHost.real r d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome)) true).toReal
    ε^2/r-ε/2^p.chalLen≤((Forking.fork (seeds d I A) (play (r:=r) R p J d y A keep)).bind
      (extractPass R p J) true).toReal := by
  rw [coupled R p J d I y keep laws A]
  let seed := seeds d I A
  let f := play (r:=r) R p J d y A keep
  have base := Forking.sq_div_sub_le_fork seed f
  have card : Fintype.card (C p.chalLen)=2^p.chalLen := by simp [C]
  rw [card,Nat.cast_pow,Nat.cast_ofNat] at base
  apply base.trans
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  rw [←PMF.bind_pure_comp]
  apply SigmaMachineRewind.mono_bind
  intro o ho
  cases o with
  | none => rfl
  | some q =>
    obtain ⟨j,a,b⟩ := q
    obtain ⟨s,_,v,v',prior,diff,left,right⟩ := Forking.mem_support_fork ho
    obtain ⟨ky,ca,ta,ac⟩ := IDFullFork.valid R p J (y s.1) A (IDRelayGame.input d s.1) (keep s.1) s.2 v j a left
    obtain ⟨ky',cb,tb,ac'⟩ := IDFullFork.valid R p J (y s.1) A (IDRelayGame.input d s.1) (keep s.1) s.2 v' j b right
    have eqT : a.t=b.t := Option.some.inj (ta.symm.trans ((IDFullFork.shared A (IDRelayGame.input d s.1) s.2 (Accepting p J (y s.1)) j v v' prior).trans tb))
    have eqY := ky.trans ky'.symm
    have ne : a.c≠b.c := fun e => diff (List.ofFn_injective (ca.symm.trans (e.trans cb)))
    have sc : IsChal p a.c := by simp [IsChal,ca]
    have sd : IsChal p b.c := by simp [IsChal,cb]
    have cert := ss (y s.1) a.t a.c a.z b.c b.z sc sd ne ac (eqT ▸ ac')
    have pure := SchnorrID.map_eq_pure_of_const
      (SigmaProtocol.extract p J a.key a.t a.c a.z b.c b.z)
      (fun w => decide (R.IsWitWord w a.key)) true (fun w hw => by rw [ky] at hw ⊢;simp [cert w hw])
    simp [extractPass,pure]
end Foundations.IDKeyFork
