import Definitions.Def_Foundations_OAEPChallengeClients

/-! # Reprogrammed encryption layers and their resource invariants
These are the concrete challenge kernels consumed by the clocked CCA
coupling. Each forced binding retains its full raw-width answer. -/
namespace Foundations.OAEPChallengeLayers
open SigabaNeo Cslib Cslib.Probability ROM OAEPGuardedGame OAEPPlusROM OAEPTableGrowth
open scoped ENNReal

noncomputable def image {α : Type} (F : α → PMF Word) (x : α × ROM.State) :=
  (F x.1).map (·,x.2)

private theorem image_fun {α : Type} (F : α → PMF Word) :
    image F=fun x => (F x.1).bind fun y => PMF.pure (y,x.2) := by
  funext x; simp [image,PMF.map,Function.comp_def]

noncomputable def guard (f : Format) (T : Trapdoor) (pk m : Word) : ROM.Game Word := fun st =>
  let d := OAEPData.block f.z f.digest m
  (uniformWord f.h).bind fun r =>
    (OAEPMaskRisk.write (OAEPMaskingROM.params f.h f.z) false f.z r st).bind
      (OAEPMaskRisk.tail true f.h f.z r d
        (image fun c => TDF.eval T.t T.impl pk (OAEPData.word f.h f.z c)))

theorem guard_law (f : Format) (T : Trapdoor) (pk m : Word) (ok : OAEPData.valid f.z f.digest m)
    (st : ROM.State) : CloseTo (encrypt f T pk m st) (guard f T pk m st)
      (st.table.length*((1/2^f.h:ℝ≥0∞)+1/2^f.z)) := by
  have h := OAEPMaskRisk.adaptive f.h f.z _ st (OAEPData.size ok)
    (image fun c => TDF.eval T.t T.impl pk (OAEPData.word f.h f.z c))
  simpa [encrypt,guard,StateT.bind,StateT.lift,bind,pure,PMF.bind_bind,PMF.map,image_fun,mul_add] using h

theorem guard_growth (f : Format) (T : Trapdoor) (pk m : Word) : Adds (guard f T pk m) 3 := by
  intro st a ha
  simp only [guard,OAEPMaskRisk.write,OAEPMaskRisk.tail,ite_true,PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff,image] at ha
  obtain ⟨r,_,_,⟨g,_,rfl⟩,_,⟨h,_,rfl⟩,_,_,rfl⟩ := ha
  simp [OAEPMaskRisk.put,program,record]

noncomputable def plusEnc (w : Widths) (T : Trapdoor) (pk m : Word) : ROM.Game Word := do
  let r ← StateT.lift (uniformWord w.seed)
  let x ← pad w m r
  StateT.lift (TDF.eval T.t T.impl pk x)

noncomputable def plus (w : Widths) (T : Trapdoor) (pk m : Word) : ROM.Game Word := fun st =>
  (uniformWord w.seed).bind fun r => (OAEPPlusMaskRisk.coins w).bind
    (OAEPPlusMaskRisk.rest true w m r st (image (TDF.eval T.t T.impl pk)))

theorem plus_law (w : Widths) (T : Trapdoor) (pk m : Word) (hm : m.length=w.msg)
    (st : ROM.State) : CloseTo (plusEnc w T pk m st) (plus w T pk m st)
      (st.table.length*((1/2^w.seed:ℝ≥0∞)+1/2^(w.msg+w.tag))) := by
  have h := OAEPPlusMaskRisk.adaptive w m st hm (image (TDF.eval T.t T.impl pk))
  simpa [plusEnc,plus,StateT.bind,StateT.lift,bind,pure,PMF.bind_bind,PMF.map,image_fun,mul_add] using h

theorem plus_growth (w : Widths) (T : Trapdoor) (pk m : Word) : Adds (plus w T pk m) 3 := by
  intro st a ha
  simp only [plus,OAEPPlusMaskRisk.rest,ite_true,OAEPMaskRisk.write,PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff,image] at ha
  obtain ⟨r,_,gt,_,_,⟨h,_,rfl⟩,_,_,rfl⟩ := ha
  simp [OAEPMaskRisk.put,OAEPPlusFreshChallenge.put,program,record]

def exponentiate (n e : ℕ) (a : Word × ROM.State) : Word × ROM.State :=
  (SAEPPlusRSA.digits n.size ((SAEPPlusRSA.number a.1)^e%n),a.2)
noncomputable def rsa (w : Widths) (n e : ℕ) (m : Word) : ROM.Game Word := fun st =>
  (uniformWord w.seed).bind fun r => (SAEPChallengeCoupling.fresh w m r st).map (exponentiate n e)

theorem rsa_law (w : Widths) (n e : ℕ) (m : Word) (hm : m.length=w.msg) (st : ROM.State) :
    CloseTo (SAEPPlusRSA.enc w n e m st) (rsa w n e m st) (st.table.length*(1/2^w.seed:ℝ≥0∞)) := by
  have h := SAEPChallengeCoupling.adaptive w m st hm (fun a => PMF.pure (exponentiate n e a))
  simpa [SAEPPlusRSA.enc,rsa,exponentiate,StateT.bind,StateT.lift,StateT.pure,bind,pure,PMF.bind_bind,
    PMF.map,Function.comp_def] using h

theorem rsa_growth (w : Widths) (n e : ℕ) (m : Word) : Adds (rsa w n e m) 3 := by
  intro st a ha
  simp only [rsa,SAEPChallengeCoupling.fresh,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at ha
  obtain ⟨r,_,_,⟨t,_,g,_,rfl⟩,rfl⟩ := ha
  simp [exponentiate,OAEPPlusFreshChallenge.put,program,record]

end Foundations.OAEPChallengeLayers
