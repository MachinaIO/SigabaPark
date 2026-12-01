import Definitions.Def_Foundations_OneAssociatedPrivacyInline

/-! The rejecting hybrid is exactly the averaged, physical one-channel
semantic-security experiment for both challenge bits. -/
namespace Foundations.OneAssociatedPrivacyTrial
open SigabaNeo Cslib Turing OneAssociatedGame OneAssociatedSemantic
open OneAssociatedPrivacyInline (host)
theorem routed {α σ : Type} (p : Params) (I : Impl MAC.sig) (km : W) (O : Fin 1 × W → StateT σ PMF W)
    (pg : P 2 α) (cs : List W) (u : σ) :
    (ProbOracleComp.runWith (host p I km O) pg (cs,u)).map (fun z => ((z.1,z.2.1),z.2.2))=
      ProbOracleComp.runWith O (route p I km pg cs) u := by
  induction pg using PFunctor.FreeM.induction generalizing cs u with
  | pure a => change (ProbOracleComp.runWith _ (pure a) _).map _ = ProbOracleComp.runWith O (pure (a,cs)) u; simp [ProbOracleComp.runWith_pure,PMF.pure_map]
  | lift_bind q k ih =>
    rw [←PFunctor.FreeM.liftBind_eq]
    rcases q with i|q
    · rw [route,Split.runWith_liftBind_inl,Split.runWith_liftBind_inl,PMF.map_bind]
      exact congrArg _ (funext fun x => ih x cs u)
    · rw [route,Split.runWith_liftBind_inr,host]
      split
      next yes =>
        simp only [yes,ite_true]
        cases h : parse p q.2 cs with
        | none => simpa [h] using ih [] cs u
        | some z =>
          obtain ⟨l,r,d⟩ := z
          simp only [h,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_sample_bind,
            ProbOracleComp.runWith_sample,sign_eq,PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.pure_bind,Function.comp_def]
          apply congrArg (PMF.bind _)
          funext v
          apply congrArg (PMF.bind _)
          funext t
          exact ih _ _ _
      next no => simpa [no] using ih (deny p q.2 cs) cs u
theorem limit (p : Cipher.Params) (E : Impl Cipher.sig) (ke : W) (b : Bool) (x : W) (u : Bool) (z : W × Bool)
    (hz : z∈(Cipher.ssOracle p E b ke (0,x) u).support) : z.1.length≤(E.machine Cipher.Alg.enc).time := by
  unfold Cipher.ssOracle at hz
  split at hz
  · rw [PMF.mem_support_pure_iff] at hz;subst z;simp
  · split at hz
    · split at hz
      · obtain ⟨w,h,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        exact ElGamalR.length_enc_le _ _ _ _ _ h
      · rw [PMF.mem_support_pure_iff] at hz;subst z;simp
    · rw [PMF.mem_support_pure_iff] at hz;subst z;simp
noncomputable def observer (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (km : W) (A : Machine 2) :=
  (OneAssociatedPrivacyInline.machine p I km A (E.machine Cipher.Alg.enc).time).fixInput (publicWord p)
theorem law (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (b : Bool) :
    (OneAssociatedCCA.privacy p E I b A).map Prod.fst =
      ((uniformWord p.mac.keyLen).bind fun k => Cipher.ssExp p.cipher E b (observer p E I k A)).map Prod.fst := by
  unfold OneAssociatedCCA.privacy Cipher.ssExp
  rw [PMF.map_bind,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext k
  rw [PMF.map_bind,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext ke
  let O := Cipher.ssOracle p.cipher E b ke
  have neutral (u : Bool) : O (0,[]) u=PMF.pure ([],u) := by
    cases u <;> simp [O,Cipher.ssOracle,OneAssociatedCaptureLaw.empty 1]
  rw [observer,Machine.runWith_fixInput,OneAssociatedPrivacyInline.faithful p I k A _ O (limit _ _ _ _) neutral,
    ←routed p I k O,PMF.map_comp,PMF.map_comp,PMF.map_comp]
  rfl
end Foundations.OneAssociatedPrivacyTrial
