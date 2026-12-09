import Definitions.Def_Foundations_LinearSigma_Exact
import Definitions.Def_Foundations_Impl_Okamoto_Linear

open SigabaNeo Cslib Foundations Foundations.LinearSigma

theorem solution {V Y : Type} [AddCommGroup V] [Module (ZMod 3) V]
    (M : Model 3 (ZMod 3) V Y) (p : SigmaProtocol.Params) (I : Impl SigmaProtocol.sig)
    (μ : PMF (ZMod 3)) (laws : Laws M p μ I) (y : Y) (allW : ∀ x, M.rel.rel x y)
    (c : List Bool) (hc : SigmaProtocol.IsChal p c) (h1 : challenge 3 c = 1) :
    ¬ SigmaProtocol.SpecialHVZK M.rel p I := by
  classical
  intro zk
  let read : List Bool → ZMod 3 := Function.invFun M.xword
  have inv (x : ZMod 3) : read (M.xword x) = x := Function.leftInverse_invFun M.xword.injective x
  let inp := encodeTuple [SigmaProtocol.paramsWord M.rel p,M.xword 0,M.yword y]
  let parse (w : List Bool) : ZMod 3 := read ((decodeTuple 2 w).getD 1 [])
  let comm := I.machine SigmaProtocol.Alg.commit
  have hμ : (comm.run inp).map parse = μ := by
    have eq := congrArg (fun P : PMF (List Bool × List Bool) => P.map fun v => read v.2) (laws.commit 0 y)
    simp only [PMF.map_comp,Function.comp_def,inv] at eq
    rw [show (fun x : ZMod 3 => x) = id from rfl,PMF.map_id] at eq
    unfold SigmaProtocol.commit out2 Impl.run at eq
    simpa only [PMF.map_comp,Function.comp_def,parse,comm,inp,show (SigmaProtocol.sig SigmaProtocol.Alg.commit).outputs.length = 2 from rfl] using eq
  let e := ZMod.finEquiv 3
  apply (finite_clock_obstruction comm inp (e.symm ∘ parse)).2
  refine ⟨(SigmaProtocol.simulate (R := M.rel) p I y c).map fun v => e.symm (read v.2),?_⟩
  intro w
  rw [← PMF.map_comp,hμ,zk.2 (e w) y (allW _) c hc,honest laws (e w) y hc]
  simp only [PMF.map_comp,Function.comp_def,h1,one_smul,inv,map_add,RingEquiv.symm_apply_apply]
