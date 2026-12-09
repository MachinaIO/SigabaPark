import Definitions.Def_Foundations_OAEPPublicLedgerGame
import Definitions.Def_Foundations_SAEPOriginalCompletion
/-! From each original three-port game to public decryption by transcript
search. The RSA simulation uses only the public modulus and exponent. -/
namespace Foundations.OAEPOriginalPublic
open SigabaNeo Cslib Cslib.Probability ROM OAEPGuardedGame OAEPPlusROM
open OAEPChecksumTables OAEPChecksumClient OAEPCheckCommands OAEPPublicLedgerGame
open OAEPTDFPublicSearch SAEPPlusRSA SAEPOriginalCompletion
open scoped ENNReal

noncomputable def publicGame (sa : Bool) (w : Widths) (F : Word → Word) (A : Machine 3)
    (b : Bool) (arg : Word) :=
  (tables w).bind fun a => (tables w).bind fun t =>
    (A.runWith (publicPort sa w t (g sa w a) (h w a) F (OAEPHonestChecks.rawAt w a) b)
      arg ([],[])).map Prod.fst

theorem exact_game (sa : Bool) (w : Widths) (F I : Word → Word) (A : Machine 3)
    (b : Bool) (arg : Word) (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x) :
    OAEPOriginalCompletion.sparse sa w F I A b arg=publicGame sa w F A b arg := by
  unfold OAEPOriginalCompletion.sparse publicGame
  apply Probability.PMF.bind_congr_on_support;intro a _
  let G := g sa w a
  let H := h w a
  let raw := OAEPHonestChecks.rawAt w a
  let svc := choose sa w G H F I raw b
  let k : OAEPTrackedChecks.K w := fun _ => none
  change (A.runWith (handler svc (OAEPTrackedChecks.sparse w)) arg ([],k)).map Prod.fst=_
  trans ((OAEPTrackedChecks.journal w ([],k)).bind fun st => A.runWith (handler svc (OAEPTrackedChecks.exposed w)) arg st).map Prod.fst
  · rw [←OAEPTrackedChecks.adaptive]
    simp [PMF.map,PMF.bind_bind,Function.comp_def]
  · simp only [OAEPTrackedChecks.journal,OAEPTrackedChecks.fill,k,RandomOracle.complete_empty,
      PMF.bind_map,PMF.map_bind,Function.comp_def]
    apply Probability.PMF.bind_congr_on_support;intro t _
    have he := congrArg (PMF.map Prod.fst) (run sa w t G H F I raw inv b A arg)
    have emp : OAEPExposureLedger.masked w t []=fun _ => none := by funext x;simp [OAEPExposureLedger.masked]
    simpa [represent,OAEPPlantedReplay.checks,OAEPPlantedReplay.images,emp,
      svc,PMF.map_comp,Function.comp_def] using he.symm

theorem plus (w : Widths) (D : Trapdoor) (hc : TDF.Correct D.t D.impl)
    (domain : ∀ k∈(TDF.keyGen D.t D.impl).support,TDF.samp D.t D.impl k.1=uniformWord (w.msg+w.tag+w.seed))
    (A : Machine 3) (b : Bool) :
    CloseTo ((OAEPPlusROM.game w D A b).map Prod.fst)
      ((TDF.keyGen D.t D.impl).bind fun k => publicGame false w (forward D k.1) A b
        (encodeTuple [TDF.paramsWord D.t,unary w.msg,unary w.seed,unary w.tag,k.1]))
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  convert OAEPOriginalCompletion.plus_sparse w D A b using 1
  apply Probability.PMF.bind_congr_on_support;intro k hk
  symm;apply exact_game;intro x hx
  apply left D hc k.1 k.2 hk
  rw [domain k hk];exact BitString.mem_support_uniformList_iff.mpr hx

theorem rsa_left (rp : RSA.Params) (p q : ℕ) (key : (p,q)∈RSA.primePairs rp.primeBits rp.e)
    (w : Widths) (fits : 2^(width w)≤p*q) (x : Word) (hx : x.length=w.msg+w.tag+w.seed) :
    root w (p*q) (exponent rp.e ((p-1)*(q-1))) (image (p*q) rp.e x)=x := by
  obtain ⟨hp,hq,hd,_,_⟩ := RSATDF.MachAssembly.primePairs_facts key
  let N := p*q
  let y := number x^rp.e%N
  have pos : 0<N := Nat.mul_pos hp.pos hq.pos
  have small : number x<2^(width w) := by
    simpa only [number,List.length_reverse,hx,width] using SigabaNeo.Lattices.Algo.val_lt x.reverse
  have hy : y<N := Nat.mod_lt _ pos
  have inv := RSATDF.MachineLemmas.rsa_inv hp hq hd (exponents rp p q key) (small.trans_le fits)
  have len : (digits N.size y).length=N.size := by simp [digits,RSA.natWord]
  change root w N _ (digits N.size y)=_
  rw [root,len,number_digits _ _ (hy.trans (Nat.lt_size_self N))]
  change (if N.size=N.size ∧ y<N ∧ y^_ % N<2^(width w) then digits (width w) (y^_ % N) else _)=_
  rw [show y^exponent rp.e ((p-1)*(q-1))%N=number x from inv]
  simp only [hy,small,and_self,ite_true]
  rw [←show x.length=width w from hx,digits_number]

theorem rsa (rp : RSA.Params) (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (m t : ℕ) (fits : ∀ pq∈RSA.primePairs rp.primeBits rp.e,2^(width (widths (pq.1*pq.2) m t))≤pq.1*pq.2)
    (A : Machine 3) (b : Bool) :
    CloseTo ((SAEPPlusRSA.game rp keys m t A b).map Prod.fst)
      ((RSA.modLaw rp keys).bind fun pq =>
        let N := pq.1*pq.2
        publicGame true (widths N m t) (image N rp.e) A b
          (encodeTuple (RSA.paramsWords rp++[digits N.size N,unary m,unary t])))
      (A.time*((2:ℝ≥0∞)^t)⁻¹) := by
  convert SAEPOriginalCompletion.sparse rp keys m t A b using 1
  apply Probability.PMF.bind_congr_on_support;intro pq hk
  have key : pq∈RSA.primePairs rp.primeBits rp.e := by simpa [RSA.modLaw,Probability.PMF.mem_support_uniformOfFinset_iff] using hk
  symm;apply exact_game;exact rsa_left rp pq.1 pq.2 key _ (fits _ key)
theorem rsa_margin (rp : RSA.Params) (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (m t L : ℕ) (positive : 0<L)
    (margin : ∀ pq∈RSA.primePairs rp.primeBits rp.e,(2*L+1)*(m+t)≤L*(pq.1*pq.2).size)
    (A : Machine 3) (b : Bool) :
    CloseTo ((SAEPPlusRSA.game rp keys m t A b).map Prod.fst)
      ((RSA.modLaw rp keys).bind fun pq =>
        let N := pq.1*pq.2
        publicGame true (widths N m t) (image N rp.e) A b
          (encodeTuple (RSA.paramsWords rp++[digits N.size N,unary m,unary t])))
      (A.time*((2:ℝ≥0∞)^t)⁻¹) := by
  apply rsa rp keys m t _ A b
  intro pq key
  have ⟨hp,hq,_,_,_⟩ := RSATDF.MachAssembly.primePairs_facts key
  have sizePos : 0<(pq.1*pq.2).size := Nat.size_pos.mpr (Nat.mul_pos hp.pos hq.pos)
  have h := margin pq key
  have small : m+t<(pq.1*pq.2).size := by
    by_contra! bad
    have x := Nat.mul_le_mul_left L bad
    have y := Nat.mul_le_mul_left L (show 1≤m+t by omega)
    nlinarith
  apply Nat.lt_size.mp
  dsimp [width,widths];omega
end Foundations.OAEPOriginalPublic
