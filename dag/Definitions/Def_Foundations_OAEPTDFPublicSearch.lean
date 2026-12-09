import Definitions.Def_Foundations_OAEPGuardedSearch
import Definitions.Def_Foundations_OAEPExposedDecryption
import Definitions.Def_Foundations_FDHTDFComponents

/-! # Public search instantiated with the specified trapdoor machines
The two functions below denote the outputs of the given deterministic
forward and inverse machines. The inverse-on-domain premise of public
search follows from TDF correctness and each padding game's sampler. -/
namespace Foundations.OAEPTDFPublicSearch
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPPlusROM
noncomputable def result (μ : PMF Word) := μ.support_nonempty.choose
theorem supported (μ : PMF Word) : result μ∈μ.support := μ.support_nonempty.choose_spec
noncomputable def forward (D : Trapdoor) (pk x : Word) := result (TDF.eval D.t D.impl pk x)
noncomputable def inverse (D : Trapdoor) (sk y : Word) := result (TDF.invert D.t D.impl sk y)

theorem forward_law (D : Trapdoor) (pk x : Word) :
    TDF.eval D.t D.impl pk x=PMF.pure (forward D pk x) :=
  FDHTDFComponents.eval_point D.t D.impl pk x _ (supported _)

theorem inverse_law (D : Trapdoor) (sk y : Word) :
    TDF.invert D.t D.impl sk y=PMF.pure (inverse D sk y) := by
  obtain ⟨w,hw⟩ := ElGamalM.run_pure_of_det (D.impl.machine TDF.Alg.invert)
    (D.impl.deterministic _ rfl) (encodeTuple [TDF.paramsWord D.t,sk,y])
  have law : TDF.invert D.t D.impl sk y =
      PMF.pure ((decodeTuple (TDF.sig TDF.Alg.invert).outputs.length w).getD 0 []) := by
    unfold TDF.invert out1 SigabaNeo.Impl.run
    rw [hw];simp
  have mem := supported (TDF.invert D.t D.impl sk y)
  change inverse D sk y∈_ at mem
  rw [law,PMF.mem_support_pure_iff] at mem
  rw [law,mem]

theorem left (D : Trapdoor) (hc : TDF.Correct D.t D.impl) (pk sk : Word)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support) (x : Word) (hx : x∈(TDF.samp D.t D.impl pk).support) :
    inverse D sk (forward D pk x)=x := by
  have eq := TDFExchange.invert_eq D.t D.impl hc pk sk x (forward D pk x) hk hx (supported _)
  have mem := supported (TDF.invert D.t D.impl sk (forward D pk x))
  change inverse D sk (forward D pk x) ∈ _ at mem
  rwa [eq,PMF.mem_support_pure_iff] at mem

theorem plus (w : Widths) (D : Trapdoor) (hc : TDF.Correct D.t D.impl) (pk sk : Word)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (domain : TDF.samp D.t D.impl pk=uniformWord (w.msg+w.tag+w.seed))
    (G H T : Word → Word) (ht : ∀ k,(T k).length=w.tag) (log : List Word) (y : Word) :
    OAEPChecksumSearch.search false w G H T (forward D pk) log y =
      OAEPExposedDecryption.checked false w G H T (forward D pk) (inverse D sk) log y := by
  apply OAEPExposedDecryption.exact_search _ _ _ _ _ _ _ ht
  intro x hx;apply left D hc pk sk hk
  rw [domain];exact BitString.mem_support_uniformList_iff.mpr hx

theorem guarded (f : Format) (D : Trapdoor) (hc : TDF.Correct D.t D.impl) (pk sk : Word)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support) (domain : uniformDomain f D)
    (H W : Word → Word) (seeds rights : List Word) (y : Word) :
    OAEPGuardedSearch.decryptPublic f.h f.z f.digest (forward D pk) H W seeds rights y =
      OAEPGuardedSearch.checked f.h f.z f.digest (forward D pk) (inverse D sk) H W seeds rights y := by
  apply OAEPGuardedSearch.exact_search
  intro x hx;apply left D hc pk sk hk
  rw [domain (pk,sk) hk]
  cases eq : OAEPData.split f.h f.z x with
  | none => simp [eq] at hx
  | some tv =>
    obtain ⟨ht,hv,re⟩ := OAEPGuardedSearch.split_spec _ _ _ tv.1 tv.2 eq
    apply (PMF.mem_support_map_iff ..).mpr
    exact ⟨tv.1++tv.2,BitString.mem_support_uniformList_iff.mpr (by simp [ht,hv]),
      by simpa [OAEPData.word,List.append_assoc] using re.symm⟩
end Foundations.OAEPTDFPublicSearch
