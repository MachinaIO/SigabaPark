import Definitions.Def_Foundations_CramerShoup_RedDriverSeed
import Definitions.Def_Foundations_CramerShoup_RedAEGame

/-! # Cipher challenge experiment of the concrete AE reduction -/
namespace Foundations.CSM.AEProof
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace QueryState CramerShoup AETrace
variable (C : Comp)
noncomputable def seeds (t : ℕ) :=
  let D := NumberKit.expSampler C.P.q t
  (restLaw C D).bind fun r => D.bind fun a => D.bind fun β => D.map fun g => (⟨a,β,g,r,[]⟩ : Seed)

theorem valid (t : ℕ) (hv : C.P.Valid) (hd : C.pC.msgLens = C.p.msgLens) (p : Seed)
    (hp : p ∈ (seeds C t).support) : Valid C true t p := by
  simp only [seeds,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hp
  obtain ⟨r,hr,a,ha,β,_,g,_,rfl⟩ := hp
  exact ⟨hv, fun _ => DHM.DHImpl.mem_support_expSampler hv.2.1.pos ha,hr,by simp,hd⟩

theorem init (b : Bool) (k x : Word) (t : ℕ) (hv : C.P.Valid) (hd : C.pC.msgLens = C.p.msgLens) :
    Installed.oracle RedTables.ae C t (host C b k) (3,x) ([],[]) =
    (seeds C t).map (fun p => (([] : Word),repr C p [])) := by
  change Physical.localO C true (Ready.cipher C t) 0 x [] ([] : Hist) = _
  have h : (Ready.cipher C t).run (x.take 1) = (seeds C t).map (fun p => pack C true p ([],[])) := by
    refine (Ready.run_cipher C hv t _).trans ?_
    simp only [seeds,PMF.map_bind,PMF.map_comp,Function.comp_def,fresh]; rfl
  simp only [Physical.localO,LocalRoutine.input,ite_true,Physical.output,h,Physical.unpack,PMF.map_comp,Function.comp_def]
  apply Cslib.Probability.PMF.map_congr_on_support; intro p hp
  rw [TotalReturn.raw_id C _ (pack_bound C true t p _ (valid C t hv hd p hp) (SeedTrace.empty C))]; rfl

noncomputable def exp (b : Bool) (k : Word) (A : Machine 2) (p : Seed) :=
  CramerShoup.run C b A p.α p.r p.β p.γ k (dqL C p.α p.r p.β p.γ) (badNone p.α p.r p.β p.γ)

theorem projected (b : Bool) (k : Word) (A : Machine 2) (t : ℕ) (hv : C.P.Valid)
    (hd : C.pC.msgLens = C.p.msgLens) (hk : k.length ≤ Sz C) :
    ((RedTables.aeM C t A).runWith (host C b k) (pwC C) []).map Prod.fst =
    ((seeds C t).bind (exp C b k A)).map Prod.fst := by
  let x := pwC C
  let O := Installed.oracle RedTables.ae C t (host C b k)
  have hi := init C b k x t hv hd
  change O (3,x) ([],[]) = _ at hi
  have fetch (p : Seed) (hp : p ∈ (seeds C t).support) :
      O (2,[]) (repr C p []) = PMF.pure (view C p,repr C p []) := by
    have v := valid C t hv hd p hp
    have e := LogStep.service C true t p ([],[]) v (SeedTrace.empty C) .view [] ([] : Hist)
    rw [(services C true t p _ v (SeedTrace.empty C)).1] at e; exact e
  have dr := DriverSeed.standard C O A x ([],[]) (seeds C t) (fun p => repr C p []) (view C) hi fetch
    (fun p hp => (redView_length C p.α p.r (rest_bounds C hv t (valid C t hv hd p hp).sampled).1).le)
  rw [TableRun.ae_run,PMF.map_comp]
  change ((redDriver C x.length A).runWith O x ([],[])).map Prod.fst = _
  rw [dr,PMF.map_bind,PMF.map_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro p hp
  exact AEGame.projected C b k t p (valid C t hv hd p hp) hk A

private theorem reorder {S T U : Type} (R : PMF S) (D : PMF T) (F : S → T → T → T → PMF U) :
    (R.bind fun r => D.bind fun a => D.bind fun β => D.bind (F r a β)) =
    (D.bind fun a => D.bind fun β => D.bind fun g => R.bind fun r => F r a β g) := by
  rw [PMF.bind_comm R D]; apply congrArg; funext a
  rw [PMF.bind_comm R D]; apply congrArg; funext β; exact PMF.bind_comm R D _

private theorem pr_eq {S T : Type} (f : PMF (Word × S)) (g : PMF (Word × T))
    (h : f.map Prod.fst = g.map Prod.fst) : pr f win = pr g win := by
  have e := congrArg (fun m : PMF Word => m.toOuterMeasure {[true]}) h
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply] at e
  exact congrArg ENNReal.toReal e

theorem law (t : ℕ) (A : Machine 2) (hv : C.P.Valid) (hd : C.pC.msgLens = C.p.msgLens) :
    CipherLaw C A (NumberKit.expSampler C.P.q t) (RedTables.aeM C t A) := by
  intro b k hk
  have kl : C.pC.keyLen ≤ (pwC C).length := by simp [pwC,Cipher.paramsWord,encodeTuple_cons,encodeTuple_nil,unary]; omega
  have p := projected C b k A t hv hd (by unfold Sz; omega)
  apply pr_eq
  apply p.trans
  apply congrArg (PMF.map Prod.fst)
  simp only [seeds,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  exact reorder _ _ (fun r a β g => exp C b k A ⟨a,β,g,r,[]⟩)

end Foundations.CSM.AEProof
