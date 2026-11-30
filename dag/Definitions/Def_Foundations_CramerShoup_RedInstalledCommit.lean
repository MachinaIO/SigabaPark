import Definitions.Def_Foundations_CramerShoup_RedExchangeStep

/-! # The actual packed TCR setup against the commitment oracle -/
namespace Foundations.CSM.InstalledCommit
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace CramerShoup
variable (C : Comp)

noncomputable def distribution (t : ℕ) :=
  let D := NumberKit.expSampler C.P.q t
  D.bind fun a => D.bind fun b => D.bind fun g => (restLaw C D).bind fun r =>
    (kReal C r b g).map fun k => (⟨a,b,g,r,k⟩ : Seed)

def committed (p : Seed) : CommitRoutine.HostState := some (CommitRoutine.target C p.β p.γ,p.r.s)
noncomputable def after (z : Word × CommitRoutine.HostState) :=
  ((Packed.wide C (Packed.pack C false)).run z.1).map (fun w => (([] : Word), TotalReturn.raw C w,z.2))

theorem setup (b : Bool) (t : ℕ) (q : Word) (hv : C.P.Valid) :
    Installed.oracle (RedTables.tcr b) C t (TCRHash.tcrOracle C.pH) (5,q) ([],none) =
    (CommitRoutine.law C t q none).bind (after C) := by
  let x := q.take 1
  let X := (prepareCommit C t).run x
  have wrap : (TotalReturn.wrap C false (prepareCommit C t)).run x = X := by
    rw [TotalReturn.wrap_step,PMF.map_comp,← PMF.bind_pure_comp]
    conv_rhs => rw [← PMF.bind_pure X]
    apply Cslib.Probability.PMF.bind_congr_on_support; intro w hw
    change w ∈ ((prepareCommit C t).run x).support at hw
    obtain ⟨a,c,rfl,ha,hc⟩ := CommitRoutine.good C hv t x w hw
    simp [Function.comp_def,TotalReturn.pair_id C a c ha hc]
  have lim : CommitQuery.limit C C.pH.keyLen = C.pH.keyLen := by
    unfold CommitQuery.limit; apply Nat.min_eq_left; unfold nn Nb Sz; omega
  change Physical.exchangeO C (TCRHash.tcrOracle C.pH) 0 true (prepareCommit C t) (Ready.tcr C) 0 C.pH.keyLen q [] none = _
  unfold Physical.exchangeO CommitRoutine.law
  rw [show LocalRoutine.input true [] (q.take (0+1)) = x from rfl,wrap,PMF.bind_bind]
  apply congrArg; funext w
  rw [PMF.bind_bind]
  apply congrArg; funext z; rcases z with ⟨key,u⟩
  simp only [Physical.output,Physical.returned,lim,Ready.tcr,Machine.run_andThenLin,PMF.map_bind,
    PMF.bind_map,after,PMF.map_comp,Function.comp_def,Physical.unpack,ite_true]

theorem seeded (b : Bool) (t : ℕ) (q : Word) (hv : C.P.Valid) (hd : C.pC.msgLens = C.p.msgLens)
    (hm : ∀ a b : ℕ, a < C.P.q → b < C.P.q → TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b])) :
    Installed.oracle (RedTables.tcr b) C t (TCRHash.tcrOracle C.pH) (5,q) ([],none) =
      (distribution C t).map (fun p => (([] : Word),pack C false p ([],[]),committed C p)) := by
  rw [setup C b t q hv,CommitRoutine.law_none C hv t q hm]
  simp only [distribution,CommitRoutine.keyed,PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
  apply congrArg; funext a; apply congrArg; funext β; apply congrArg; funext g
  apply Cslib.Probability.PMF.bind_congr_on_support; intro r hr
  rw [← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro k hk
  let p : Seed := ⟨a,β,g,r,k⟩
  have key := Ready.key_bound C r β g k hk
  have valid : Valid C false t p := ⟨hv,by simp,hr,key,hd⟩
  have h := PackSeed.base C r a β g k (rest_bounds C hv t hr).1 key
  change ((Packed.wide C (Packed.pack C false)).run (ddhState C r a β g k)).map _ = _
  rw [h,PMF.pure_map]
  change PMF.pure (([] : Word),TotalReturn.raw C (pack C false p ([],[])),committed C p) = _
  rw [TotalReturn.raw_id C _ (pack_bound C false t p _ valid (SeedTrace.empty C))]
  rfl

end Foundations.CSM.InstalledCommit
