import Definitions.Def_Foundations_IDPublicWitness
/-! # Generated-key extraction in Attack Game 19.2
The honest identification generator supplies both relation words. A tape
adapter reads the public key from the standard one-way challenge packet. -/
namespace Foundations.IDOneWayExperiment
open SigabaNeo Cslib SigmaProtocol IDHostCircuit
noncomputable def generator (d : ID.Params) (I : Impl ID.sig) : Impl OneWayKeyGen.sig where
  machine _ := (GlueP.wordMP (encodeTuple [ID.paramsWord d])).andThenLin (I.machine ID.Alg.gen)
  deterministic i hi := by contradiction
theorem keygen (R : Relation) (p : OneWayKeyGen.Params) (d : ID.Params) (I : Impl ID.sig) :
    OneWayKeyGen.gen R p (generator d I)=ID.gen d I := by
  unfold OneWayKeyGen.gen ID.gen out2 Impl.run
  simp only [generator,Machine.run_andThenLin,GlueP.run_wordMP,PMF.pure_bind]
  rfl
theorem valid (R : Relation) (p : OneWayKeyGen.Params) (d : ID.Params) (I : Impl ID.sig)
    (keys : ∀ k∈(ID.gen d I).support, OneWayKeyGen.InR R k.1 k.2) :
    OneWayKeyGen.KeyGenValid R p (generator d I) := by
  unfold OneWayKeyGen.KeyGenValid
  rw [keygen];exact keys
noncomputable def key : Wire IDNativeOutput.raw := (root IDNativeOutput.raw).atField 1
def cap (pw : W) (n : ℕ) := 2*pw.length+2*n+2
noncomputable def wrap (pw : W) (n : ℕ) (B : Machine) := (key.gate (cap pw n)).M.andThenLin B
theorem run (pw vk : W) (n : ℕ) (B : Machine) (fit : vk.length≤n) :
    (wrap pw n B).run (encodeTuple [pw,vk])=B.run vk := by
  have h : (encodeTuple [pw,vk]).length≤cap pw n := by rw [GGMRoutine.len_pair];unfold cap;omega
  let v : IDNativeOutput.raw.D (cap pw n) := ⟨_,h⟩
  have f : key.value (cap pw n) v=vk := (value_at _ _ _ _).trans (nth_tuple [pw,vk] 1)
  have read : (key.gate (cap pw n)).M.run (encodeTuple [pw,vk])=PMF.pure vk :=
    (key.run (cap pw n) v).trans (congrArg PMF.pure f)
  rw [wrap,Machine.run_andThenLin,read,PMF.pure_bind]
open Classical in
theorem game (R : Relation) (p : OneWayKeyGen.Params) (d : ID.Params) (I : Impl ID.sig)
    (B : Machine) (y : W → R.Y) (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1) :
    (OneWayKeyGen.owExp R p (generator d I) (wrap (OneWayKeyGen.paramsWord R p) (I.machine ID.Alg.gen).time B)).map
      (fun a => decide (OneWayKeyGen.InR R a.1 a.2))=IDPublicWitness.oneWay R d I y B := by
  classical
  rw [OneWayKeyGen.owExp,keygen,PMF.map_bind,IDPublicWitness.oneWay]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  rw [run _ _ _ _ (IDGeneratedSessions.fits d I k hk),PMF.map_comp]
  apply congrArg (fun f => PMF.map f (B.run k.1))
  funext w
  have h : OneWayKeyGen.InR R k.1 w ↔ R.IsWitWord w (y k.1) := by
    constructor
    · rintro ⟨v,hv,good⟩
      exact (R.encY.injective (hv.trans (keys k hk).symm)) ▸ good
    · exact fun good => ⟨y k.1,keys k hk,good⟩
  simp only [Function.comp_apply,propext h]
open Classical in
theorem advantage (R : Relation) (p : OneWayKeyGen.Params) (d : ID.Params) (I : Impl ID.sig)
    (B : Machine) (y : W → R.Y) (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1) :
    prob (OneWayKeyGen.owExp R p (generator d I) (wrap (OneWayKeyGen.paramsWord R p) (I.machine ID.Alg.gen).time B))
      (fun a => OneWayKeyGen.InR R a.1 a.2)=(IDPublicWitness.oneWay R d I y B true).toReal := by
  have eq := congrArg (fun Q : PMF Bool => (Q true).toReal) (game R p d I B y keys)
  simpa only [Split.map_apply_true,decide_eq_true_eq,prob] using eq
theorem uniform : ∃ K d : ℕ,∀ (pw : W) (n : ℕ) (B : Machine),(wrap pw n B).cost≤K*(pw.length+n+B.cost+1)^d := by
  obtain ⟨C,e,F⟩ := key.cost
  refine ⟨500000*C*3^e,e+1,?_⟩
  intro pw n B
  have f := (key.gate (cap pw n)).cost.trans (F (cap pw n))
  have room : cap pw n+1≤ 3*(pw.length+n+B.cost+1) := by unfold cap;omega
  calc
    _ ≤ 500000*(key.gate (cap pw n)).M.cost*B.cost := Machine.cost_andThenLin_le_mul .. 
    _ ≤ 500000*(C*(3*(pw.length+n+B.cost+1))^e)*(pw.length+n+B.cost+1) := by
      gcongr
      exact f.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left room e))
      omega
    _ = _ := by rw [mul_pow,pow_succ];ring
end Foundations.IDOneWayExperiment
