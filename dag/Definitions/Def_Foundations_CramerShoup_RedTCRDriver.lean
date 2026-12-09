import Definitions.Def_Foundations_CramerShoup_RedDriverSeed
import Definitions.Def_Foundations_CramerShoup_RedInstalledCommit
import Definitions.Def_Foundations_CramerShoup_RedTCRCore

/-! # Unrolling commitment, view fetch, and witness retrieval in the TCR experiment -/
namespace Foundations.CSM.TCRDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace CramerShoup
open InstalledCommit
variable (C : Comp)

theorem valid (t : ℕ) (hv : C.P.Valid) (hd : C.pC.msgLens = C.p.msgLens) (p : Seed)
    (hp : p ∈ (distribution C t).support) :
    Valid C false t p ∧ p.β < C.P.q ∧ p.γ < C.P.q := by
  simp only [distribution,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hp
  obtain ⟨a,_,β,hβ,g,hg,r,hr,k,hk,rfl⟩ := hp
  exact ⟨⟨hv,by simp,hr,Ready.key_bound C r β g k hk,hd⟩,
    DHM.DHImpl.mem_support_expSampler hv.2.1.pos hβ,DHM.DHImpl.mem_support_expSampler hv.2.1.pos hg⟩

theorem driver {U : Type} (O : Fin 6 × Word → StateT U PMF Word) (u : U) (A : Machine 2)
    (h : ∀ a ∈ (O (5,TCRHash.paramsWord C.pH) u).support, ∀ z ∈ (O (4,[]) a.2).support,
      z.1.length ≤ redViewLen C) :
    (WitnessDriver.driver C A).runWith O (TCRHash.paramsWord C.pH) u =
    (O (5,TCRHash.paramsWord C.pH) u).bind fun a => (O (4,[]) a.2).bind fun z =>
      (WitnessDriver.core C A).runWith (fun q => O (q.1.castSucc.castSucc,q.2)) z.1 z.2 := by
  rw [WitnessDriver.driver,InSubmit.runWith_submit _ _ _ _ rfl]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro a ha
  exact QFetchU.machine_law [] (redViewLen C) (fun q => O (q.1.castSucc,q.2)) _ a.2 (h a ha)

private theorem seeded_driver {U V : Type} (O : Fin 6 × Word → StateT U PMF Word) (s : U) (A : Machine 2)
    (μ : PMF V) (repr : V → U) (view : V → Word)
    (hi : O (5,TCRHash.paramsWord C.pH) s = μ.map (fun p => (([] : Word),repr p)))
    (hv : ∀ p ∈ μ.support, O (4,[]) (repr p) = PMF.pure (view p,repr p))
    (hl : ∀ p ∈ μ.support, (view p).length ≤ redViewLen C) :
    (WitnessDriver.driver C A).runWith O (TCRHash.paramsWord C.pH) s = μ.bind fun p =>
        (WitnessDriver.core C A).runWith (fun q => O (q.1.castSucc.castSucc,q.2)) (view p) (repr p) :=
  DriverSeed.expand _ _ _ _ _ _ _ _ hi hv hl (driver C O s A)

theorem run (b : Bool) (t : ℕ) (A : Machine 2) (hv : C.P.Valid) (hd : C.pC.msgLens = C.p.msgLens)
    (hm : ∀ a b : ℕ, a < C.P.q → b < C.P.q → TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b])) :
    (RedTables.tcrM b C t A).runWith (TCRHash.tcrOracle C.pH) (TCRHash.paramsWord C.pH) none =
      (distribution C t).bind fun p =>
        ((WitnessDriver.core C A).runWith (TCRCore.oracle C b p) (view C p) ([],[])).map
          (fun y => (y.1,committed C p)) := by
  let host := TCRHash.tcrOracle C.pH
  let O := Installed.oracle (RedTables.tcr b) C t host
  let x := TCRHash.paramsWord C.pH
  have hi := InstalledCommit.seeded C b t x hv hd hm
  change O (5,x) ([],none) = (distribution C t).map (fun p => (([] : Word),TCRCore.repr C p (committed C p) ([],[]))) at hi
  have fetch (p : Seed) (hp : p ∈ (distribution C t).support) :
      O (4,[]) (TCRCore.repr C p (committed C p) ([],[])) =
      PMF.pure (view C p,TCRCore.repr C p (committed C p) ([],[])) := by
    have v := (valid C t hv hd p hp).1
    have e := LogStep.service C false t p ([],[]) v (SeedTrace.empty C) .view [] (committed C p)
    rw [(services C false t p _ v (SeedTrace.empty C)).1] at e; exact e
  have dr := seeded_driver C O ([],none) A (distribution C t) (fun p => TCRCore.repr C p (committed C p) ([],[]))
    (view C) hi fetch (fun p hp => (redView_length C p.α p.r (rest_bounds C hv t (valid C t hv hd p hp).1.sampled).1).le)
  rw [TableRun.tcr_run]
  change ((WitnessDriver.driver C A).runWith O x ([],none)).map _ = _
  rw [dr,PMF.map_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro p hp
  change ((WitnessDriver.core C A).runWith (TCRCore.actual C host b t) (view C p)
    (TCRCore.repr C p (committed C p) ([],[]))).map _ = _
  rw [← TCRCore.run C host b t p (valid C t hv hd p hp).1 _ A,PMF.map_comp]; rfl

end Foundations.CSM.TCRDriver
