import Definitions.Def_Foundations_IDNominationJudge
/-! # Ordinary four-channel success equals the one-channel fork judge's success
The named verifier checks the actual commitment, sampled challenge and response.
The probability equality includes all original coins and the generated transcript bank. -/
namespace Foundations.IDNamedBankGame
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork IDNormalizedPorts IDSessionKernel IDBankChronology
attribute [local irreducible] IDPublicNomination.machine IDNamedClient.machine IDRepeatedHost.real
set_option maxRecDepth 8192
noncomputable def score {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (y : R.Y)
    (A : Machine 4) (x : W) (keep : W → W) (ts : List W) (bits : W) (v : Fin r → C p.chalLen) :=
  let a := IDFullFork.rep A x (ts,bits) (Accepting p J y) v
  (IDRepeatedHost.winner (IDNormalHost.project keep a.1.2.1).2).isSome
theorem judged (R : Relation) (p : Params) (J : Impl sig) (y : R.Y) (k : Config)
    (width : k.h=p.chalLen) (A : Machine 4) (time : A.time≤k.T) (vk x : W) (ts : List W)
    (key : vk.length≤k.keySize) (sup : (encodeTuple ts).length≤k.U) (keep : W → W)
    (law : IDDirectBridge.Laws k.p k.I p.chalLen vk keep (Accepting p J y)) (v : Fin k.r → C p.chalLen) :
    ((IDNamedClient.machine k A vk ts).runWith IDNativeReplay.bank x (List.ofFn v,[])).map
      (fun a => (IDNativeForkGame.judge R p J y v (a.1,a.2.2)).1.isSome)=
      (uniformWord A.time).map (fun b => score R p J y A x keep ts b v) := by
  obtain ⟨dp,I,r,h,T,U,K⟩ := k
  change h=p.chalLen at width
  subst h
  rw [←external p.chalLen,IDNamedClient.run _ A time vk ts key sup keep (Accepting p J y) law,
    IDOriginalTranscript.live,PMF.map_bind,PMF.map_bind,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro bits hb
  rw [recorded]
  simp only [PMF.pure_map,Function.comp_apply]
  apply congrArg PMF.pure
  have fit := (IDFreshBudget.sharp r p.chalLen A x bits ts (Accepting p J y)).length_runWithAnswers_le (fun _ => false) (List.ofFn v)
  exact IDNominationJudge.equality R p J y keep _ _ _ v fit
    (IDSessionLog.history A x bits ts (Accepting p J y) (List.ofFn v))
noncomputable def views (R : Relation) (d : ID.Params) (I : Impl ID.sig) (y : W → R.Y) :=
  (ID.gen d I).map (fun k => (y k.1,IDRelayGame.input d k.1))
noncomputable def avg (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (y : R.Y)
    (A : Machine 4) (x : W) (T : PMF W) (keep : W → W) :=
  (PMF.iid T A.time).bind fun ts => (uniformWord A.time).bind fun b =>
    (PMF.uniformOfFintype (Fin r → C p.chalLen)).map fun v => score R p J y A x keep (List.ofFn ts) b v
noncomputable def branch (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (y : R.Y)
    (B : Machine 1) (x : W) := (PMF.uniformOfFintype (Fin r → C p.chalLen)).bind fun v =>
    (B.runWith IDNativeReplay.bank x (List.ofFn v,[])).map
      (fun a => (IDNativeForkGame.judge R p J y v (a.1,a.2.2)).1.isSome)
theorem honest (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (y : R.Y) (A : Machine 4)
    (d : ID.Params) (I : Impl ID.sig) (vk sk x : W) (keep : W → W) (law : IDDirectBridge.Laws d I p.chalLen vk keep (Accepting p J y)) :
    avg r R p J y A x (IDTranscript.transcript d I vk sk) keep=
      (A.runWith (IDRepeatedHost.host d I vk sk) x (IDRepeatedHost.initial r)).map
      (fun a => (IDRepeatedHost.winner a.2.2).isSome) := by
  rw [IDSingleChallenge.complete d I vk sk keep _ law A x]
  simp only [avg,PMF.map_comp,PMF.map_bind,PMF.bind_map,Function.comp_apply]
  apply congrArg (PMF.bind _);funext vs
  apply congrArg (PMF.bind _);funext b
  rw [IDFreshBudget.bank]
  simp only [PMF.map_comp,Function.comp_def];rfl
private theorem swap {V X B : Type} (u : PMF V) (a : PMF X) (t : PMF B) (f : V → X → B → Bool) :
    u.bind (fun v => a.bind (fun s => t.map (f v s))) =
      a.bind (fun s => t.bind (fun b => u.map (fun v => f v s b))) := by
  rw [PMF.bind_comm u a];apply congrArg (PMF.bind a);funext s
  simp only [←PMF.bind_pure_comp];exact PMF.bind_comm ..
private theorem fixed {S U B : Type} (bits : PMF B) (V : PMF S) (D : S → PMF U) (O : PMF U)
    (score : S → B → Bool) (judge : U → Bool) (run : O=V.bind D)
    (win : ∀ s∈V.support,(D s).map judge=bits.map (score s)) :
    O.map judge=V.bind (fun s => bits.map (score s)) := by
  rw [run,PMF.map_bind];exact PMF.bind_congr_on_support _ _ _ win
theorem machine_branch (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (y : R.Y) (A : Machine 4)
    (d : ID.Params) (I : Impl ID.sig) (vk : W) (M : Machine) (keep : W → W)
    (key : vk.length≤(I.machine ID.Alg.gen).time)
    (law : IDDirectBridge.Laws d I p.chalLen vk keep (Accepting p J y))
    (fit : ∀ vs∈(PMF.iid (M.run (IDRelayGame.input d vk)) A.time).support,
      (encodeTuple (List.ofFn vs)).length≤A.time*(2*IDHonestReply.limit I+1)) :
    let cfg := IDGeneratedSessions.config d I r p.chalLen A
    let x := IDRelayGame.input d vk
    branch r R p J y (IDPublicNomination.machine cfg A M) x=avg r R p J y A x (M.run x) keep := by
  intro cfg x
  let V := PMF.iid (M.run x) A.time
  let U := PMF.uniformOfFintype (Fin r → C p.chalLen)
  let S := fun (v : Fin r → C p.chalLen) (ts : Fin A.time → W) (b : W) =>
    score R p J y A x keep (List.ofFn ts) b v
  refine Eq.trans ?_ (swap U V (uniformWord A.time) S)
  apply congrArg (PMF.bind U);funext v
  let f := fun a : W × IDNativeReplay.Bank p.chalLen => (IDNativeForkGame.judge R p J y v (a.1,a.2.2)).1.isSome
  let D := fun vs : Fin A.time → W => (IDNamedClient.machine cfg A vk (List.ofFn vs)).runWith IDNativeReplay.bank x (List.ofFn v,[])
  apply fixed (uniformWord A.time) V D _ (S v) f
  · have run := IDPublicNomination.execution cfg A M (Nat.le_refl _) vk key keep _ law (queue p.chalLen) (List.ofFn v,[]) fit
    change (IDPublicNomination.machine cfg A M).runWith (encoded (queue p.chalLen)) x (List.ofFn v,[]) =
      V.bind (fun vs => (IDNamedClient.machine cfg A vk (List.ofFn vs)).runWith (encoded (queue p.chalLen)) x (List.ofFn v,[])) at run
    simpa only [external p.chalLen] using run
  · intro vs hv
    exact judged R p J y cfg rfl A (Nat.le_refl _) vk x _ key (fit vs hv) keep law v
theorem bindGame (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params) (I : Impl ID.sig)
    (y : W → R.Y) (B : Machine 1) :
    IDNativeForkGame.game r R p J B (views R d I y)=(ID.gen d I).bind (fun k => branch r R p J (y k.1) B (IDRelayGame.input d k.1)) := by
  rw [IDNativeForkGame.game,views,PMF.bind_map];rfl
theorem coupled (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params) (I : Impl ID.sig)
    (A : Machine 4) (M : Machine) (y : W → R.Y) (keep : W → W → W)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (sim : ∀ k∈(ID.gen d I).support,M.run (IDRelayGame.input d k.1)=IDTranscript.transcript d I k.1 k.2) :
    let cfg := IDGeneratedSessions.config d I r p.chalLen A
    IDNativeForkGame.game r R p J (IDPublicNomination.machine cfg A M) (views R d I y)=
      (IDRepeatedHost.real r d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) := by
  intro cfg
  rw [bindGame,IDRepeatedHost.real,PMF.map_bind]
  apply PMF.bind_congr_on_support
  intro k hk
  have fit (vs) (hv : vs∈(PMF.iid (M.run (IDRelayGame.input d k.1)) A.time).support) : (encodeTuple (List.ofFn vs)).length≤cfg.U := by
    rw [sim k hk] at hv
    exact IDNativeGame.bound cfg A k.1 k.2 (List.ofFn vs) ((PMF.mem_support_map_iff ..).mpr ⟨vs,hv,rfl⟩)
  exact (machine_branch r R p J (y k.1) A d I k.1 M (keep _) (IDGeneratedSessions.fits _ _ _ hk) (laws k hk) fit).trans
    ((congrArg (fun T => avg r R p J (y k.1) A (IDRelayGame.input d k.1) T (keep k.1)) (sim k hk)).trans
      (honest r R p J (y k.1) A d I k.1 k.2 _ (keep _) (laws k hk)))
end Foundations.IDNamedBankGame
