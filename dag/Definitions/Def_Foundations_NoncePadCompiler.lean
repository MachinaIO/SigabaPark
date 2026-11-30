import Definitions.Def_Foundations_CW_TapeRed
import Definitions.Def_Foundations_NonceTagSecurity

/-! # A native nonce-pad reduction for adversaries querying nonce and message together
The forwarding machine samples one hash key, evaluates the implemented hash on the message,
and forwards the caller-supplied nonce to the host pad oracle. -/
namespace Foundations.NoncePadCompiler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.Relay
open CWR
variable (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig)

noncomputable def compiled (A : Machine 1) : Machine 1 :=
  InlineFwd.fwdMachine (HfE pM pF hashKeyLen eps hImpl) (Fetch.fetch A) []
    (QE pM pF hashKeyLen eps hImpl) (LE pF)

theorem runWith_compiled {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (A : Machine 1) (x : List Bool) (t : τ) :
    (compiled pM pF hashKeyLen eps hImpl A).runWith O' x t =
      ((Fetch.fetch A).runWith (OjE pM pF hashKeyLen eps hImpl O') x (none, t)).map
        fun r => (r.1, r.2.2) := by
  unfold compiled
  refine InlineFwd.runWith_fwdMachine (HfE pM pF hashKeyLen eps hImpl) _ [] _ _ O' encS
    (InvK hashKeyLen) (OjE pM pF hashKeyLen eps hImpl O') (fun o => ?_) ?_ ?_ none
    (fun _ h => by cases h) rfl x t
  · unfold HfE QE; split_ifs <;> simp [fwdF]
  · intro o b s _ hs
    rw [layout_G (Mc := Hm hImpl)]
    simp only [layout_G (Mc := Hm hImpl)]
    by_cases ho : o = 0
    · subst ho
      have h := fwdRuns_of_sruns O' _ _ (sruns_evMain pM pF hashKeyLen eps hImpl) _ ⟨b, s, hs, rfl⟩
      have e1 : (fun u => ProbOracleComp.runWith O'
          (Fev pM pF hashKeyLen eps hImpl (G (Hm hImpl) b (lv [] (encS s)))) u) =
          fun t => (OjE pM pF hashKeyLen eps hImpl O' (0, b) (s, t)).map
            fun r => (G (Hm hImpl) b (lv r.1 (encS r.2.1)), r.2.2) := by
        funext t
        exact law_evMain pM pF hashKeyLen eps hImpl O' b s hs t
      rw [e1] at h
      simpa [HfE] using h
    · have h := fwdRuns_of_sruns O' _ _ (srF (Hm hImpl) hashKeyLen []) _ ⟨b, s, hs, rfl⟩
      have e1 : (fun u => ProbOracleComp.runWith O' (ProbOracleComp.sample
          ((embedF (eW (Hm hImpl)) (G (Hm hImpl) b (lv [] (encS s)))) <$>
          Prog.denote (fetchP hashKeyLen [])
            (fun i => G (Hm hImpl) b (lv [] (encS s)) (eW (Hm hImpl) i)))) u) =
          fun t => (OjE pM pF hashKeyLen eps hImpl O' (o, b) (s, t)).map
            fun r => (G (Hm hImpl) b (lv r.1 (encS r.2.1)), r.2.2) := by
        funext t
        rw [law_fetch _ _ _ O' b s hs t]
        simp [OjE, ho]
      rw [e1] at h
      simpa [HfE, ho] using h
  · intro o b s t _ hs r hr
    unfold CWR.LE
    by_cases ho : o = 0
    · simp only [OjE, ho, if_true] at hr
      obtain ⟨h1, h2⟩ := ojE_le pM pF hashKeyLen eps hImpl O' b s t r hr
      exact ⟨h2 ▸ hs, by omega⟩
    · simp only [OjE, ho, if_false] at hr
      rcases s with _ | k
      · simp only [oj1, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
        obtain ⟨k, hk, rfl⟩ := hr
        exact ⟨fun k' h => by cases h; exact BitString.length_of_mem_support_uniformList hk,
          by simp⟩
      · simp only [oj1, PMF.mem_support_pure_iff] at hr; subst hr
        exact ⟨hs, by simp⟩

noncomputable def factor :=
  (InlineFwd.fwdFactor0 (HfE pM pF hashKeyLen eps hImpl) (QE pM pF hashKeyLen eps hImpl) (LE pF) 0 * InlineFwd.wsFactor 0)*111

theorem cost (A : Machine 1) :
    (compiled pM pF hashKeyLen eps hImpl A).cost ≤ factor pM pF hashKeyLen eps hImpl*A.cost := by
  have h := InlineFwd.cost_fwdMachine_le (HfE pM pF hashKeyLen eps hImpl) (Fetch.fetch A) []
    (QE pM pF hashKeyLen eps hImpl) (LE pF)
  exact le_trans h ((Nat.mul_le_mul_left _ (Fetch.cost_fetch_le A)).trans_eq (Nat.mul_assoc ..).symm)

theorem eval {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) (v m k : List Bool)
    (hv : v.length=pF.inLen) (hm : MAC.IsMsg pM m) (u : σ) :
    ojE pM pF hashKeyLen eps hImpl O (v++m) (some k) u =
      ((Hm hImpl).run (encodeTuple [pwH pM pF hashKeyLen eps,k,m])).bind fun w =>
        (O (0,v) u).map fun y =>
          (CarterWegman.addTag pF.outLen (StreamCipher.dec1 w) (y.1.take pF.outLen),(some k,y.2)) := by
  have len : (v++m).length≤LqE pM pF+1 := by
    have := le_maxL pM.msgLens hm
    simp only [List.length_append,LqE,hv];omega
  simp only [ojE,Cq,List.take_of_length_le len,List.take_left' hv,List.drop_left' hv]
theorem sampled (O : Fin 1 × List Bool → StateT Unit PMF (List Bool)) (A : Machine 1) (x : List Bool) :
    (compiled pM pF hashKeyLen eps hImpl A).runWith O x () =
      (uniformWord hashKeyLen).bind fun k =>
        (A.runWith (ORf pM pF hashKeyLen eps hImpl O) [] (some k,())).map fun y => (y.1,y.2.2) := by
  rw [runWith_compiled,Fetch.runWith_fetch,oj_castSucc]
  simp only [OjE,show (1:Fin 2)≠0 by decide,if_false,oj1,PMF.bind_bind,PMF.pure_bind,PMF.map_bind]

end Foundations.NoncePadCompiler
