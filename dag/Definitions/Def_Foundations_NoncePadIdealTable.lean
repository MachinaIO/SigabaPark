import Definitions.Def_Foundations_NoncePadTypedGame

/-! The uniformly sampled native binary pad table is uniformly distributed on
nonce-indexed residue tables, including the zero-bit tag case. -/
namespace Foundations.NoncePadIdealTable
open SigabaNeo Cslib NonceWordFilter NonceFilteredForger SigabaNeo.Lattices.Algo
open Cslib.Crypto.Protocols.CarterWegman (sign)
theorem wordUndo (n : ℕ) (w : W) (len : w.length=n) : PRF.funWord (PRF.wordFun n w)=w := by
  rw [←len,PRF.funWord_wordFun]
def input (p : NonceMAC.Params) : (Fin p.nonceLen → Bool) ≃ N p where
  toFun x := ⟨PRF.funWord x,PRF.funWord_length x⟩
  invFun x := PRF.wordFun p.nonceLen x.val
  left_inv := PRF.wordFun_funWord
  right_inv x := Subtype.ext (wordUndo _ _ x.property)
noncomputable def output (n : ℕ) : (Fin n → Bool) ≃ ZMod (2^n) where
  toFun x := dec n (PRF.funWord x)
  invFun z := PRF.wordFun n (CarterWegman.wordOf n z)
  left_inv x := by dsimp only;rw [CarterWegman.wordOf_dec (PRF.funWord_length x),PRF.wordFun_funWord]
  right_inv z := by dsimp only;rw [wordUndo _ _ (CarterWegman.length_wordOf n z),CarterWegman.dec_wordOf]
noncomputable def table (p : NonceMAC.Params) (n : ℕ) := (input p).arrowCongr (output n)
theorem uniform (p : NonceMAC.Params) (n : ℕ) :
    (Probability.PMF.uniformOfFintype (PRF.Funs p.nonceLen n)).map (table p n)=
      Probability.PMF.uniformOfFintype (N p → ZMod (2^n)) := Probability.PMF.uniformOfFintype_map_equiv _

noncomputable def raw (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (k : W)
    (g : PRF.Funs f.inLen f.outLen) (a v : W) :=
  if hm : MAC.IsMsg p a then CarterWegman.wordOf f.outLen
    (NonceTagSecurity.hash p f h eps H k ⟨a,hm⟩+dec f.outLen (PRF.funWord (g (PRF.wordFun f.inLen v)))) else []
theorem eval (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (k : W)
    (g : PRF.Funs f.inLen f.outLen) (a v : W) (hm : MAC.IsMsg p a) (hv : v.length=f.inLen) :
    CWR.ORf p f h eps H (PRF.evalOracle f.inLen (PRF.applyFun g)) (0,v++a) (some k,())=
      PMF.pure (raw p f h eps H k g a v,some k,()) := by
  let ph := CarterWegman.dufParams p f h eps
  let pw := UHF.dufParamsWord ph
  let hash := CarterWegmanPoly.hash_pure H pw k a
  let y := PRF.funWord (g (PRF.wordFun f.inLen v))
  change CWR.ojE p f h eps H _ _ _ _=_
  rw [NoncePadCompiler.eval _ _ _ _ _ _ _ _ _ hv hm]
  have actual := (Glue.out1_eq_map H UHF.Alg.hash rfl pw [k,a]).symm.trans hash.choose_spec
  simp only [PRF.evalOracle,hv,ite_true,PRF.applyFun,PMF.pure_map,List.take_of_length_le (PRF.funWord_length _).le]
  change ((H.machine UHF.Alg.hash).run (encodeTuple [pw,k,a])).bind (fun w => PMF.pure (CarterWegman.addTag f.outLen (StreamCipher.dec1 w) y,some k,()))=_
  let wrap := fun w => (CarterWegman.addTag f.outLen w y,some k,())
  change ((H.machine UHF.Alg.hash).run (encodeTuple [pw,k,a])).map (wrap ∘ StreamCipher.dec1)=_
  rw [←PMF.map_comp,actual,PMF.pure_map]
  dsimp only [wrap]
  rw [raw,dif_pos hm]
  congr 2
  rw [←CarterWegman.wordOf_dec (CarterWegman.length_addTag f.outLen hash.choose y),CarterWegman.dec_addTag]
  change CarterWegman.wordOf _ (_+_)=CarterWegman.wordOf _ (UHF.digest (2^f.outLen) hash.choose+_)
  rw [CarterWegman.digest_eq_dec]

theorem view (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1) :
    let m := NonceTagMachine.params p f
    let D := NoncePadFiltered.machine p f h eps H A
    let B := adapt (p:=m) (CarterWegman.wordOf f.outLen) (A.machine.runOracle A.time (NonceMAC.paramsWord m)) []
    (PRF.prfExp f (PRF.idealFun f) D).map (fun z => MAC.Accepts z.1)=
      (uniformWord h).bind fun k =>
        (Probability.PMF.uniformOfFintype (N m → ZMod (2^f.outLen))).bind fun g =>
          let t := fun q : Args m => sign (NonceTagSecurity.hash p f h eps H) k (g q.2) q.1
          (evaluate t B).map (NonceWordGame.score (CarterWegman.wordOf f.outLen) t) := by
  intro m D B
  unfold PRF.prfExp PRF.idealFun
  simp only [PMF.bind_map,PMF.map_bind,D,NoncePadFiltered.sampled,PMF.map_comp,Function.comp_def]
  rw [PMF.bind_comm,←uniform m f.outLen]
  apply congrArg (PMF.bind _);funext k
  simp only [PMF.bind_map,Function.comp_apply]
  apply congrArg (PMF.bind _);funext g
  rw [NoncePadFilteredGame.fixed m _ _ (raw p f h eps H k g) (fun a v ha hv => eval p f h eps H k g a v ha hv)]
  apply NoncePadTypedGame.view
  intro q
  rw [raw,dif_pos (show MAC.IsMsg p q.1.val from q.1.property)]
  rfl
end Foundations.NoncePadIdealTable
