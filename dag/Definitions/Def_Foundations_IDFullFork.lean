import Definitions.Def_Foundations_IDNominate
/-! # Tight repeated extraction from the native four-channel attacker
The original attacker may interleave all slots and submit malformed calls.
The rewinder nominates a chronological challenge only after the experiment
wins, and fixes the precomputed transcript vector and all private bits. -/
namespace Foundations.IDFullFork
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork IDNormalHost IDNominate
abbrev Seed := List W × W
noncomputable def seeds (A : Machine 4) (T : PMF W) : PMF Seed :=
  ((PMF.iid T A.time).map List.ofFn).bind (fun ts => (uniformWord A.time).map (ts,·))
noncomputable def rep {r h : ℕ} (A : Machine 4) (x : W) (s : Seed) (g : W → W → W → Prop) (v : Fin r → C h) :=
  OracleComp.runWithAnswers (fun _ => false) (IDSingleChallenge.program (r:=r) A x s.2 s.1 g) (List.ofFn v)
noncomputable def play {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (y : R.Y)
    (A : Machine 4) (x : W) (keep : W → W) (s : Seed) (v : Fin r → C p.chalLen) : Option (Fin r) × Pass R.Y :=
  let out := rep A x s (Accepting p J y) v
  match nom keep out.1.2.1 v out.2 with
  | none => (none,⟨y,[],[],[]⟩)
  | some (j,t,c,z) => (some j,⟨y,t,List.ofFn c,z⟩)
private theorem facts {r h : ℕ} (A : Machine 4) (x : W) (keep : W → W) (s : Seed)
    (g : W → W → W → Prop) (v : Fin r → C h) :
    let out := rep A x s g v
    (nom keep out.1.2.1 v out.2).isSome=(IDRepeatedHost.winner (project keep out.1.2.1).2).isSome ∧
      ∀ j t c z,nom keep out.1.2.1 v out.2=some (j,t,c,z) → out.2[j.val]?=some t ∧ v j=c ∧ g t (List.ofFn c) z :=
  outcome _ _ _ _ _ ((IDFreshBudget.sharp r h A x s.2 s.1 g).length_runWithAnswers_le _ _)
    (IDSessionLog.history A x s.2 s.1 g _)
private theorem accepted {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (y : R.Y) (A : Machine 4) (x : W)
    (keep : W → W) (s : Seed) (v : Fin r → C p.chalLen) :
    (play R p J y A x keep s v).1.isSome=
      (IDRepeatedHost.winner (project keep (rep A x s (Accepting p J y) v).1.2.1).2).isSome := by
  rw [← (facts A x keep s (Accepting p J y) v).1];unfold play;dsimp only;split <;> simp_all
theorem valid {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (y : R.Y) (A : Machine 4) (x : W)
    (keep : W → W) (s : Seed) (v : Fin r → C p.chalLen) (j : Fin r) (a : Pass R.Y)
    (eq : play R p J y A x keep s v=(some j,a)) :
    a.key=y ∧ a.c=List.ofFn (v j) ∧ (rep A x s (Accepting p J y) v).2[j.val]?=some a.t ∧ Accepting p J y a.t a.c a.z := by
  dsimp only [play] at eq
  split at eq
  · cases eq
  next j' t c z e =>
    cases eq
    obtain ⟨l,hc,hgood⟩ := (facts A x keep s (Accepting p J y) v).2 _ _ _ _ e
    exact ⟨rfl,congrArg List.ofFn hc.symm,l,hgood⟩
theorem shared {r h : ℕ} (A : Machine 4) (x : W) (s : Seed) (g : W → W → W → Prop) (j : Fin r)
    (v v' : Fin r → C h) (prior : ∀ i<j,v i=v' i) :
    (rep A x s g v).2[j.val]?=(rep A x s g v').2[j.val]? := by
  have eq := OracleComp.take_runWithAnswers (fun _ : Fin h => false) (IDSingleChallenge.program (r:=r) A x s.2 s.1 g)
    (answers:=List.ofFn v) (answers':=List.ofFn v') (n:=j.val) (by
      refine List.ext_getElem (by simp) fun k hk _ => ?_
      simp only [List.length_take,List.length_ofFn] at hk
      simp only [List.getElem_take,List.getElem_ofFn]
      exact prior _ (Fin.mk_lt_of_lt_val (by omega)))
  simpa [rep,List.getElem?_take] using congrArg (fun a : List W => a[j.val]?) eq
noncomputable def game (r : ℕ) (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (A : Machine 4) (x : W) :=
  (A.runWith (IDRepeatedHost.host p I vk sk) x (IDRepeatedHost.initial r)).map (fun a => (IDRepeatedHost.winner a.2.2).isSome)
theorem coupled {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (y : R.Y) (d : ID.Params) (I : Impl ID.sig)
    (vk sk : W) (keep : W → W) (laws : IDDirectBridge.Laws d I p.chalLen vk keep (Accepting p J y))
    (A : Machine 4) (x : W) :
    game r d I vk sk A x=Forking.accept (seeds A (IDTranscript.transcript d I vk sk)) (play (r:=r) R p J y A x keep) := by
  unfold game Forking.accept seeds
  rw [IDSingleChallenge.complete d I vk sk keep (Accepting p J y) laws A x]
  simp only [Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.map_comp,PMF.map_bind,PMF.bind_bind,PMF.bind_map,Function.comp_apply]
  apply congrArg (PMF.bind _);funext ts
  apply congrArg (PMF.bind _);funext b
  rw [IDFreshBudget.bank]
  simp only [PMF.map_comp,←PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind,Function.comp_apply]
  apply congrArg (PMF.bind _);funext v
  rw [accepted]
  rfl
open Classical in
theorem security {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J) (y : R.Y)
    (d : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (laws : IDDirectBridge.Laws d I p.chalLen vk keep (Accepting p J y)) (A : Machine 4) (x : W) :
    let ε := (game r d I vk sk A x true).toReal
    ε^2/r-ε/2^p.chalLen≤((Forking.fork (seeds A (IDTranscript.transcript d I vk sk)) (play (r:=r) R p J y A x keep)).bind
      (extractPass R p J) true).toReal := by
  rw [coupled R p J y d I vk sk keep laws A x]
  let seed := seeds A (IDTranscript.transcript d I vk sk)
  let f := play (r:=r) R p J y A x keep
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
    obtain ⟨ky,ca,ta,ac⟩ := valid R p J y A x keep s v j a left
    obtain ⟨ky',cb,tb,ac'⟩ := valid R p J y A x keep s v' j b right
    have eqT : a.t=b.t := Option.some.inj (ta.symm.trans ((shared A x s (Accepting p J y) j v v' prior).trans tb))
    have eqY := ky.trans ky'.symm
    have ne : a.c≠b.c := fun e => diff (List.ofFn_injective (ca.symm.trans (e.trans cb)))
    have sc : IsChal p a.c := by simp [IsChal,ca]
    have sd : IsChal p b.c := by simp [IsChal,cb]
    have cert := ss y a.t a.c a.z b.c b.z sc sd ne ac (eqT ▸ ac')
    have pure := SchnorrID.map_eq_pure_of_const
      (SigmaProtocol.extract p J a.key a.t a.c a.z b.c b.z)
      (fun w => decide (R.IsWitWord w a.key)) true (fun w hw => by rw [ky] at hw ⊢;simp [cert w hw])
    simp [extractPass,pure]
end Foundations.IDFullFork
