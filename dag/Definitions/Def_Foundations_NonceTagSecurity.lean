import Definitions.Def_Foundations_NonceTagBudget

/-! # Native Carter–Wegman nonce-MAC security with implemented algorithms
For binary tags, modulus 2^w includes the zero-width case. The bound charges
the distinguishing gap of the induced nonce-pad adversary and the one-guess
difference-universality or uniform-tag error. -/
namespace Foundations.NonceTagSecurity
open SigabaNeo Cslib NonceWordFilter NonceFilteredForger
open Cslib.Crypto.Protocols.CarterWegman
open SigabaNeo.Lattices.Algo (dec)
open NonceTagMachine (system params)

def base (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) : MAC.Params := ⟨bits,h+f.keyLen,lens⟩

theorem eval_pure (f : PRF.Params) (F : Impl PRF.sig) (k v : W) : ∃ y, PRF.eval f F k v = PMF.pure y := by
  obtain ⟨w,hw⟩ := CarterWegmanPoly.run_pure (F.machine PRF.Alg.eval) (F.deterministic _ rfl)
    (encodeTuple [PRF.paramsWord f,k,v])
  refine ⟨StreamCipher.dec1 w,?_⟩
  unfold PRF.eval PRF.evalWith
  rw [Glue.out1_eq_map _ _ rfl,hw,PMF.pure_map]

noncomputable def pad (f : PRF.Params) (F : Impl PRF.sig) (k v : W) : ZMod (2^f.outLen) :=
  dec f.outLen (eval_pure f F k v).choose

def read (w : ℕ) (t : W) : Option (ZMod (2^w)) := if t.length=w then some (dec w t) else none

theorem inverse (w : ℕ) (y : ZMod (2^w)) : read w (CarterWegman.wordOf w y) = some y := by
  simp [read,CarterWegman.length_wordOf,CarterWegman.dec_wordOf]

noncomputable def hash (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (k : W) (m : HashPrediction.Msg p.msgLens) : ZMod (2^f.outLen) :=
  NonceHashHybrid.hash (CarterWegman.dufParams p f h eps) H k m

theorem tag (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig)
    (k : W) (hk : k.length=p.keyLen) (q : Args (params p f)) :
    NonceMAC.sign (params p f) (system p f h eps H F) k q.1.val q.2.val =
      PMF.pure (CarterWegman.wordOf f.outLen (hash p f h eps H (k.take h) q.1 + pad f F (k.drop h) q.2.val)) := by
  let ph := CarterWegman.dufParams p f h eps
  let z := CarterWegmanPoly.hash_pure H (UHF.dufParamsWord ph) (k.take h) q.1.val
  let y := eval_pure f F (k.drop h) q.2.val
  rw [NonceTagMachine.sign_law p f h eps H F _ _ _ hk q.1.property q.2.property,
    show CWM.pwH p f h eps = UHF.dufParamsWord ph from rfl,z.choose_spec,PMF.pure_bind,y.choose_spec,PMF.pure_map]
  apply congrArg PMF.pure
  rw [←CarterWegman.wordOf_dec (CarterWegman.length_addTag f.outLen z.choose y.choose),CarterWegman.dec_addTag]
  apply congrArg (CarterWegman.wordOf f.outLen)
  change dec f.outLen z.choose + _ = UHF.digest (2^f.outLen) z.choose + _
  rw [CarterWegman.digest_eq_dec]
  rfl

theorem correct (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig) :
    NonceMAC.Correct (params p f) (system p f h eps H F) := by
  intro k m v hk hm hv
  let q : Args (params p f) := (⟨m,hm⟩,⟨v,hv⟩)
  have honest (mpar : NonceMAC.Params) (J : Impl NonceMAC.sig) (k m v t : W)
      (hs : NonceMAC.sign mpar J k m v=PMF.pure t)
      (hv : NonceMAC.accepts mpar J k m t v=(NonceMAC.sign mpar J k m v).map (fun z => decide (z=t))) :
      NonceMAC.honestLaw mpar J k m v true=1 := by
    rw [NonceMAC.honestLaw,hs,PMF.pure_bind,hv,hs,PMF.pure_map];simp
  exact honest _ _ k m v _ (tag p f h eps H F k hk q)
    (NonceTagMachine.verify_law p f h eps H F k m _ v hk hm hv)


theorem security (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig)
    (duf : UHF.EpsDUF (CarterWegman.dufParams (base bits h f lens) f h eps) H) (hn : 0 ≤ eps)
    (fallback : NonceFilteredTrace.Item (params (base bits h f lens) f) (ZMod (2^f.outLen))) (A : Machine 1) :
    let p := base bits h f lens
    let m := params p f
    let ph := CarterWegman.dufParams p f h eps
    let a := A.machine.runOracle A.time (NonceMAC.paramsWord m)
    let B := forger (CarterWegman.wordOf f.outLen) (read f.outLen) fallback a
    let D := nonceFnDistinguisher (uniformWord h) (NonceHashHybrid.hash ph H) B
    let P := (uniformWord f.keyLen).map fun k (v : N m) => pad f F k v.val
    let U := Probability.PMF.uniformOfFintype (N m → ZMod (2^f.outLen))
    prob (NonceMAC.forgeExp m (system p f h eps H F) A) (·=true) ≤
      |prob (P.bind D) (·=true) - prob (U.bind D) (·=true)| + max (eps : ℝ) (1/((2^f.outLen:ℕ):ℝ)) := by
  let p := base bits h f lens
  let m := params p f
  let ph := CarterWegman.dufParams p f h eps
  letI : NeZero ph.modulus := ⟨by change 2^f.outLen ≠ (0:ℕ);positivity⟩
  let J := system p f h eps H F
  let enc := CarterWegman.wordOf f.outLen
  let table := NonceNativeBound.table ph H bits f.keyLen f.inLen (fun k v => pad f F k v.val)
  have hs (k : W) (hk : k.length=h+f.keyLen) (q : Args m) :
      NonceMAC.sign m J k q.1.val q.2.val = PMF.pure (enc (table k q)) := tag p f h eps H F k hk q
  apply NonceNativeBound.security ph H duf hn bits f.keyLen f.inLen J enc (read f.outLen) (inverse _)
    (fun k v => pad f F k v.val) fallback hs _ A
  intro k hk q t
  apply (NonceTagMachine.verify_law p f h eps H F k q.1.val t q.2.val hk q.1.property q.2.property).trans
  change (NonceMAC.sign m J k q.1.val q.2.val).map _ = _
  rw [hs k hk q,PMF.pure_map]
  simp [eq_comm,table]

end Foundations.NonceTagSecurity
