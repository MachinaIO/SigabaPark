import Definitions.Def_Foundations_SaltedRawSecurity
import Definitions.Def_Foundations_EnhancedSaltBridge
import Definitions.Def_Foundations_EnhancedSaltTarget

/-! # Adaptive enhanced digest security for the raw base reducer

Canonical valid forgeries with a fresh digest yield a base signature. Repeated digests yield an enhanced target collision, including when the forged signature carries a different salt. -/
namespace Foundations.EnhancedSaltRaw
open SigabaNeo Cslib Cslib.Probability.PMF SaltedTargetRelay EnhancedSaltBridge
open EnhancedSaltTarget (repeated)
open SaltedRawSecurity (pick wire base)
open SaltedNativeBridge (signer)
open MerkleSlotExtraction (test)
def valid (p : TCRHash.Params) (H : W → W → W) (V : W → W → Bool) (z : W × Log) :=
  let a := pick z.1
  wire a=z.1 ∧ a.2.1.length=p.keyLen ∧ TCRHash.IsMsg p a.1 ∧ (∀ e∈z.2,e.1≠a.1) ∧
    V (H a.2.1 a.1) a.2.2=true

theorem security (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (sk : W) (D : Machine) (B Q : ℕ) [NeZero Q] (hk : p.keyLen≤B) (ht : D.time≤B)
    (eval : ∀ r m, r.length=p.keyLen → TCRHash.IsMsg p m →
      D.run (encodeTuple [m,r])=PMF.pure (NativeSaltedSignature.digest p h r m))
    (domain : ∀ r m,r.length=p.keyLen → TCRHash.IsMsg p m →
      Signature.IsMsg b ((NativeSaltedSignature.digest p h) r m))
    (V : W → W → Bool) (A : Machine 1) (x : W) (hw : A.time≤B) (hq : ∀ z∈(A.runWith (honest p (fun r m => signer b s sk (NativeSaltedSignature.digest p h r m))) x []).support, z.2.length≤Q) :
    let H := NativeSaltedSignature.digest p h
    let sign := fun r m => signer b s sk (H r m)
    let μ := A.runWith (honest p sign) x []
    let R := SaltedReducerGame.reducer false B p.keyLen D p.msgLens.toList A (s.machine Signature.Alg.sign).time
    let forg := (R.runWith (Signature.signOracle b s none sk) x []).map (fun z => (z.1,z.2.map Prod.fst))
    let C := EnhancedSaltTarget.forger p sign (pick <$> A.machine.runOracle A.time x) Q
    (μ.map (test (valid p H V))) true ≤ (forg.map (test (base b V))) true +
      (Q:ENNReal)*(EnhancedSaltTarget.game p h C) true := by
  classical
  intro H sign μ R forg C
  let F := fun (z : W × Log) => ((SaltedForgeryTape.extract false B D).run z.1).map (fun v => (v,messages H z.2))
  have raw : forg = μ.bind F := EnhancedSaltBridge.run p b s sk D H eval domain B hk ht A x
  let hit := fun z : W × Log => repeated p H Q (pick z.1,z.2)
  have coll := EnhancedSaltTarget.loss p h sign (pick <$> A.machine.runOracle A.time x) Q
  simp only [ProbOracleComp.runWith_map,PMF.map_comp] at coll
  change (μ.map (test hit)) true ≤ (Q:ENNReal)*(EnhancedSaltTarget.game p h C) true at coll
  apply le_trans _ (add_le_add_right coll _)
  rw [raw,PMF.map_bind]
  have one (z : W × Log) (hz : z∈μ.support) :
      PMF.pure (test (valid p H V) z) true ≤ ((F z).map (test (base b V))) true + PMF.pure (test hit z) true := by
    by_cases good : valid p H V z
    · obtain ⟨code,rs,ms,newmsg,vfy⟩ := good
      let a := pick z.1
      by_cases old : H a.2.1 a.1 ∈ messages H z.2
      · obtain ⟨e,he,eq⟩ := List.mem_map.mp old
        have hh : hit z := ⟨hq z hz,rs,ms,newmsg,e,he,eq⟩
        have hv : valid p H V z := ⟨code,rs,ms,newmsg,vfy⟩
        simp [test,hh,hv]
      · have len := (StreamCipher.length_output_le A _ x [] z hz).trans hw
        rw [← code] at len
        change (encodeTuple [a.1,encodeTuple [a.2.2,a.2.1]]).length≤B at len
        simp only [PRFMAC.length_two] at len
        have ext := SaltedReducerGame.candidate false B D H a.1 a.2.2 a.2.1 (by omega) (by omega) (by omega) ht (eval _ _ rs ms)
        have ok : base b V (encodeTuple [H a.2.1 a.1,a.2.2],messages H z.2) :=
          ⟨_,_,rfl,domain _ _ rs ms,old,vfy⟩
        have he : F z=PMF.pure (encodeTuple [H a.2.1 a.1,a.2.2],messages H z.2) := by
          unfold F
          rw [show z.1=encodeTuple [a.1,encodeTuple [a.2.2,a.2.1]] from code.symm,ext,PMF.pure_map]
          rfl
        rw [he,PMF.pure_map]
        have hc : test (base b V) (encodeTuple [H a.2.1 a.1,a.2.2],messages H z.2)=true := by simp [test,ok]
        rw [hc]
        exact (PMF.coe_le_one ..).trans (by simp)
    · simp [test,good]
  simp only [← PMF.bind_pure_comp (f:=test (valid p H V)),← PMF.bind_pure_comp (f:=test hit),PMF.bind_apply,← ENNReal.tsum_add]
  apply tsum_le_tsum;intro z
  by_cases hmem : z∈μ.support
  · simpa [Function.comp_def,mul_add] using mul_le_mul_of_nonneg_left (one z hmem) (zero_le (a:=μ z))
  · have zero : μ z=0 := by simpa using hmem
    simp [zero]
end Foundations.EnhancedSaltRaw
