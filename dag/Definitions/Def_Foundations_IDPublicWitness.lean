import Definitions.Def_Foundations_IDNamedBankGame
/-! # A repeated impersonator yields an inverter taking only the public key
Boneh–Shoup, Lemma 19.17. The compiled inverter constructs the ID and Sigma
headers on tape, generates transcripts before impersonation and performs the
two-pass extraction. The square is taken after honest key generation. -/
namespace Foundations.IDPublicWitness
open SigabaNeo Cslib SigmaProtocol IDHostCircuit IDNormalizedPorts
structure Header where
  id : W
  sigma : W
  width : ℕ
def size (i : Header) := i.id.length+i.sigma.length+i.width
abbrev input : Input Header size where
  D := fun i => {vk : W // vk.length≤ i.width}
  word := fun _ x => x.val
  cap := Header.width
  fits := fun _ x => x.property
  poly := MerkleBounds.linear (by intro i;unfold size;omega)
noncomputable def header : Wire input :=
  let id := IDCheckedRegisters.param input Header.id (MerkleBounds.linear (by intro i;unfold size;omega))
  let sig := IDCheckedRegisters.param input Header.sigma (MerkleBounds.linear (by intro i;unfold size;omega))
  let key := root input
  tupleW [id.pair key,sig,key]
def packet (i : Header) (vk : W) := encodeTuple [encodeTuple [i.id,vk],i.sigma,vk]
def limit (i : Header) := 4*i.id.length+6*i.width+2*i.sigma.length+7
theorem room (i : Header) (vk : W) (fit : vk.length≤ i.width) : (packet i vk).length≤limit i := by
  simp only [packet,GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,limit];omega
theorem write (i : Header) (vk : W) (fit : vk.length≤ i.width) :
    (header.gate i).M.run vk=PMF.pure (packet i vk) := by
  let d : input.D i := ⟨vk,fit⟩
  apply (header.run i d).trans
  exact congrArg PMF.pure ((tuple_value _ i d).trans rfl)
noncomputable def build (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params)
    (I : Impl ID.sig) (A : Machine 4) (M : Machine) :=
  let i : Header := ⟨ID.paramsWord d,paramsWord R p,(I.machine ID.Alg.gen).time⟩
  let B := IDPublicNomination.machine (IDGeneratedSessions.config d I r p.chalLen A) A M
  (header.gate i).M.andThenLin (IDHostRandom.machine (IDHostWitness.build B r p.chalLen (limit i) J))
open Classical in
noncomputable def oneWay (R : Relation) (d : ID.Params) (I : Impl ID.sig) (y : W → R.Y) (B : Machine) :=
  (ID.gen d I).bind (fun k => (B.run k.1).map (fun w => decide (R.IsWitWord w (y k.1))))
attribute [local irreducible] IDPublicNomination.machine IDHostRandom.machine
set_option maxRecDepth 8192
private theorem header_run (i : Header) (B : Machine) (vk : W) (fit : vk.length ≤ i.width) :
    (((header.gate i).M.andThenLin B).run vk)=B.run (packet i vk) := by
  rw [Machine.run_andThenLin,write i vk fit,PMF.pure_bind]
private theorem transport {Y : Type} (D : PMF (W × W)) (y : W → Y) (x : W → W)
    (input : Y × W → W) (E B : Machine) (test : Y → W → Bool)
    (exec : ∀ k∈D.support,B.run k.1=E.run (input (y k.1,x k.1))) :
    (D.map (fun k => (y k.1,x k.1))).bind (fun a => (E.run (input a)).map (test a.1))=
      D.bind (fun k => (B.run k.1).map (test (y k.1))) := by
  rw [PMF.bind_map];apply Probability.PMF.bind_congr_on_support
  intro k hk;exact congrArg (PMF.map (test (y k.1))) (exec k hk).symm
open Classical in
private theorem ordinary (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (B : Machine 1)
    (d : ID.Params) (I : Impl ID.sig) (y : W → R.Y) (i : Header)
    (id : i.id=ID.paramsWord d) (sigma : i.sigma=paramsWord R p) (width : i.width=(I.machine ID.Alg.gen).time)
    (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1) :
    IDSampledSecurity.invert r (limit i) R p J B (IDNamedBankGame.views R d I y)=
      oneWay R d I y ((header.gate i).M.andThenLin (IDHostRandom.machine (IDHostWitness.build B r p.chalLen (limit i) J))) := by
  let E := IDHostRandom.machine (IDHostWitness.build B r p.chalLen (limit i) J)
  let combine := fun s : R.Y × W => encodeTuple [s.2,paramsWord R p,R.encY s.1]
  let test := fun v : R.Y => fun w : W => decide (R.IsWitWord w v)
  apply transport (ID.gen d I) y (IDRelayGame.input d) combine E ((header.gate i).M.andThenLin E) test
  intro k hk
  have key : k.1.length ≤ i.width := width ▸ IDGeneratedSessions.fits _ _ _ hk
  exact (header_run i E k.1 key).trans (congrArg E.run (by simp only [combine,packet,id,sigma,keys k hk,IDRelayGame.input]))
open Classical in
theorem native (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (d : ID.Params) (I : Impl ID.sig) (A : Machine 4) (M : Machine) (y : W → R.Y)
    (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1) :
    let cfg := IDGeneratedSessions.config d I r p.chalLen A
    let ε := (IDNativeForkGame.game r R p J (IDPublicNomination.machine cfg A M) (IDNamedBankGame.views R d I y) true).toReal
    ε^2/r-ε/2^p.chalLen≤(oneWay R d I y (build r R p J d I A M) true).toReal := by
  let i : Header := ⟨ID.paramsWord d,paramsWord R p,(I.machine ID.Alg.gen).time⟩
  let cfg := IDGeneratedSessions.config d I r p.chalLen A
  let B := IDPublicNomination.machine cfg A M
  let views := IDNamedBankGame.views R d I y
  have fit (s) (hs : s∈views.support) : (encodeTuple [s.2,paramsWord R p,R.encY s.1]).length≤limit i := by
    obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
    rw [keys k hk];exact room i k.1 (IDGeneratedSessions.fits _ _ _ hk)
  have fork := IDSampledSecurity.security r (limit i) R p J ss B views fit
  exact fork.trans_eq (congrArg (fun D : PMF Bool => (D true).toReal)
    (ordinary r R p J B d I y i rfl rfl rfl keys))
open Classical in
theorem security (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (d : ID.Params) (I : Impl ID.sig) (A : Machine 4) (M : Machine) (y : W → R.Y) (keep : W → W → W)
    (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (sim : ∀ k∈(ID.gen d I).support,M.run (IDRelayGame.input d k.1)=IDTranscript.transcript d I k.1 k.2) :
    let ε := ((IDRepeatedHost.real r d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true).toReal
    ε^2/r-ε/2^p.chalLen≤(oneWay R d I y (build r R p J d I A M) true).toReal := by
  have pass := native r R p J ss d I A M y keys
  dsimp only at pass
  rw [IDNamedBankGame.coupled r R p J d I A M y keep laws sim] at pass
  exact pass
end Foundations.IDPublicWitness
