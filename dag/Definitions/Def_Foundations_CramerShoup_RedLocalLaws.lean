import Definitions.Def_Foundations_CramerShoup_RedLocalDriver

set_option maxRecDepth 768

/-! # Acceptance laws of the concrete DDH and KDF reduction machines -/
namespace Foundations.CSM.LocalLaws
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace CramerShoup
variable (C : Comp)

private theorem accept {S : Type} (P : PMF (Word × S)) :
    (P.map Prod.fst) [true] = P.toOuterMeasure {z | z.1 = [true]} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

theorem ddh (b : Bool) (t : ℕ) (A : Machine 2) (hv : C.P.Valid) (hd : C.pC.msgLens = C.p.msgLens) :
    DDHLaw C b A (NumberKit.expSampler C.P.q t) (RedTables.ddhM b C t A) := by
  intro a β γ
  let R := restLaw C (NumberKit.expSampler C.P.q t)
  let μ := R.bind fun r => (kReal C r β γ).map fun k => (⟨a,β,γ,r,k⟩ : Seed)
  let x := C.P.elt a ++ C.P.elt β ++ C.P.elt γ
  have hl : x.length = 3*C.P.width := by simp [x,length_elt]; omega
  have hn : x.length ≤ Nb C := by rw [hl]; unfold Nb Sz; omega
  have valid (p : Seed) (hp : p ∈ μ.support) : Valid C false t p := by
    unfold μ at hp; rw [PMF.mem_support_bind_iff] at hp; obtain ⟨r,hr,hp⟩ := hp
    rw [PMF.mem_support_map_iff] at hp; obtain ⟨k,hk,rfl⟩ := hp
    exact ⟨hv,by simp,hr,Ready.key_bound C r β γ k hk,hd⟩
  have hi : (Ready.ddh C t).run x = μ.map (fun p => pack C false p ([],[])) := by
    refine (Ready.run_ddh C hv t a β γ).trans ?_
    simp only [μ,R,PMF.map_bind,PMF.map_comp,Function.comp_def,fresh] <;> rfl
  have run := LocalDriver.seeded C false b t A x μ hl hn valid hi
  simp only [LocalDriver.machine,Bool.false_eq_true,ite_false] at run
  apply (congrArg (fun (d : PMF Word) => d [true]) run).trans
  rw [accept]
  simp only [μ,R,PMF.bind_bind,PMF.bind_map]; rfl

private theorem reorder {S T U : Type} (R : PMF S) (D : PMF T) (F : S → T → T → PMF U) :
    (R.bind fun r => D.bind fun a => D.bind (F r a)) =
    (D.bind fun a => D.bind fun g => R.bind fun r => F r a g) := by
  rw [PMF.bind_comm R D]; apply congrArg; funext a
  exact PMF.bind_comm R D (fun r g => F r a g)

noncomputable def sampleK (t β : ℕ) (z : Word) :=
  let D := NumberKit.expSampler C.P.q t
  (restLaw C D).bind fun r => D.bind fun a => D.map fun g => (⟨a,β,g,r,z⟩ : Seed)

private theorem validK (t β : ℕ) (z : Word) (hz : z.length = C.pK.zLen) (hv : C.P.Valid) (hd : C.pC.msgLens = C.p.msgLens)
    (p : Seed) (hp : p ∈ (sampleK C t β z).support) : Valid C true t p := by
    unfold sampleK at hp; rw [PMF.mem_support_bind_iff] at hp; obtain ⟨r,hr,hp⟩ := hp
    rw [PMF.mem_support_bind_iff] at hp; obtain ⟨a,ha,hp⟩ := hp
    rw [PMF.mem_support_map_iff] at hp; obtain ⟨g,_,rfl⟩ := hp
    have hk : C.pK.zLen ≤ (pwK C).length := by simp [pwK,KDF.paramsWord,encodeTuple_cons,encodeTuple_nil,unary]; omega
    refine ⟨hv,fun _ => DHM.DHImpl.mem_support_expSampler hv.2.1.pos ha,hr,?_,hd⟩
    change z.length ≤ Sz C; unfold Sz; omega

private theorem initK (t β : ℕ) (z : Word) (hz : z.length = C.pK.zLen) (hv : C.P.Valid) :
    (LocalDriver.init C true t).run (encodeTuple [pwK C,C.P.elt β,z]) =
      (sampleK C t β z).map (fun p => pack C true p ([],[])) := by
  simp only [LocalDriver.init,ite_true]
  refine (Ready.run_kdf C hv t β z hz).trans ?_
  simp only [sampleK,PMF.map_bind,PMF.map_comp,Function.comp_def,fresh] <;> rfl

noncomputable def experiment (b : Bool) (A : Machine 2) (p : Seed) :=
  CramerShoup.run C b A p.α p.r p.β p.γ p.k (LocalDecrypt.localLaw C true p.α p.β p.γ p.r) (fun _ => False)

private theorem sampled (b : Bool) (t : ℕ) (A : Machine 2) (hv : C.P.Valid) (hd : C.pC.msgLens = C.p.msgLens)
    (β : ℕ) (z : Word) (hz : z.length = C.pK.zLen) :
    (LocalDriver.machine true b C t A).run (encodeTuple [pwK C,C.P.elt β,z]) =
    ((sampleK C t β z).bind (experiment C b A)).map Prod.fst :=
  LocalDriver.seeded C true b t A _ _ (redKdf_length C β z hz) (kdf_input_fits C β z hz)
    (validK C t β z hz hv hd) (initK C t β z hz hv)

private theorem mass (b : Bool) (t β : ℕ) (A : Machine 2) (z : Word) :
    let D := NumberKit.expSampler C.P.q t
    (sampleK C t β z).bind (experiment C b A) =
      D.bind fun a => D.bind fun g => (restLaw C D).bind fun r =>
        CramerShoup.run C b A a r β g z (dqL C a r β g) (badNone a r β g) := by
  intro D
  simp only [sampleK,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  exact reorder (restLaw C D) D (fun r a g => experiment C b A ⟨a,β,g,r,z⟩)

private theorem of_run (b : Bool) (t : ℕ) (A : Machine 2) (M : Machine)
    (h : ∀ β z, z.length = C.pK.zLen → M.run (encodeTuple [pwK C,C.P.elt β,z]) =
      ((sampleK C t β z).bind (experiment C b A)).map Prod.fst) :
    KDFLaw C b A (NumberKit.expSampler C.P.q t) M := by
  intro β z hz
  apply (congrArg (fun (P : PMF Word) => P [true]) (h β z hz)).trans
  rw [accept,mass]; rfl

theorem kdf (b : Bool) (t : ℕ) (A : Machine 2) (hv : C.P.Valid) (hd : C.pC.msgLens = C.p.msgLens) :
    KDFLaw C b A (NumberKit.expSampler C.P.q t) (RedTables.kdfM b C t A) := by
  have law := of_run C b t A _ (sampled C b t A hv hd)
  simp only [LocalDriver.machine,ite_true] at law
  exact law

end Foundations.CSM.LocalLaws
