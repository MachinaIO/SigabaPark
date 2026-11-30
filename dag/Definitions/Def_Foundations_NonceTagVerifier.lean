import Definitions.Def_Foundations_HashAuthCost
import Definitions.Def_Foundations_NonceNativeBound

/-! # Compile a deterministic nonce signer into a signer/verifier pair
The verifier handles arbitrarily long candidate tags using a bounded parser
and an impossible comparison word one bit longer than the signer's clock. -/
namespace Foundations.NonceTagVerifier
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM
open HashAuthTape (Word guarded guardedP guarded_shape guarded_run compareP cmp_shape cmp_out)
open HashAuthMachine (decoded sentinel decodeP run_decoded stageCost)

def prepP (new : Word) (N : ℕ) : Prog 42 :=
  rdL 0 39 (N+1) [1,2,3,4,7] ⨾ putW 5 new ⨾ frmL 6 N [5,2,3,7] ⨾ frmL 41 (8*N+8) [6,4]

theorem prep_shape (b : Word) (N : ℕ) :
    (prepP b N).LoopFree ∧ (prepP b N).CoinFree :=
  ⟨⟨lf_rdL .., loopFree_putW .., lf_frmL .., lf_frmL ..⟩,
    SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..)
      (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..)))⟩

theorem prep_out (a b k m t v : Word) (N : ℕ) (hb : b.length ≤ N)
    (hx : (encodeTuple [a,k,m,t,v]).length ≤ N) :
    run (prepP b N) (inputStore 0 (encodeTuple [a,k,m,t,v])) 41 =
      encodeTuple [encodeTuple [b,k,m,v],t] := by
  have h := hx
  simp [GGM.length_encodeTuple'] at h
  rw [prepP,run_seq,run_rdL_input [1,2,3,4,7] (by unfold Reserved; decide) (N+1) [a,k,m,t,v] rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> omega)
    _ (by simp [inputStore]) (by simp [inputStore])
    (by intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp [inputStore])
    (by intro i hi h0; simp [inputStore,h0]),run_seq,run_putW,run_seq]
  rw [run_frmL_full 6 N [5,2,3,7] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  rw [run_frmL 41 (8*N+8) [6,4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL]

noncomputable def verifier (M : Machine) (b : Word) (N : ℕ) : Machine :=
  Carry.carry (guarded (prepP b N) N (encodeTuple [[],sentinel M.time])) (decoded M)
    (boundedM (compareP N) (8*N+8)) (32*N+32)

theorem run_verifier (M : Machine) (a b k m t v : Word) (N : ℕ)
    (hb : b.length ≤ N) (hT : M.time+1 ≤ N)
    (hsmall : t.length ≤ M.time → (encodeTuple [a,k,m,t,v]).length ≤ N) :
    (verifier M b N).run (encodeTuple [a,k,m,t,v]) =
      ((M.run (encodeTuple [b,k,m,v])).map fun w =>
        encodeTuple [[decide (StreamCipher.dec1 w = t)]]) := by
  let x := encodeTuple [a,k,m,t,v]
  let d := sentinel M.time
  let P := guarded (prepP b N) N (encodeTuple [[],d])
  let C := boundedM (compareP N) (8*N+8)
  have hc (u v : Word) (hu : u.length ≤ N) (hv : v.length ≤ N) :
      C.run (encodeTuple [u,v]) = PMF.pure (encodeTuple [[decide (u=v)]]) := by
    have he : (encodeTuple [u,v]).length ≤ 8*N+8 := by simp [GGM.length_encodeTuple']; omega
    rw [show C = _ from rfl,run_boundedM _ (cmp_shape N).1 (cmp_shape N).2,
      List.take_of_length_le (by omega),cmp_out _ _ _ hu hv]
  have go (arg v : Word) (hv : v.length ≤ N) (harg : (encodeTuple [arg,v]).length ≤ 32*N+32)
      (hp : P.run x = PMF.pure (encodeTuple [arg,v])) :
      (verifier M b N).run x = (M.run arg).map fun w =>
        encodeTuple [[decide (StreamCipher.dec1 w = v)]] := by
    rw [verifier,Carry.run_carry_tuple _ _ _ _ x arg [v] hp harg,run_decoded,PMF.bind_map,
      ← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    exact hc _ _ ((length_dec1_le _).trans ((length_le_time_of_mem M _ _ hw).trans (by omega))) hv
  have hp := guarded_run (prepP b N) (prep_shape ..).1 (prep_shape ..).2 N (encodeTuple [[],d]) x
  by_cases h : x.length ≤ N
  · have h' : (encodeTuple [a,k,m,t,v]).length ≤ N := h
    simp [x, h',prep_out _ _ _ _ _ _ _ hb h'] at hp
    simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h'
    exact go _ _ (by omega) (by simp [GGM.length_encodeTuple']; omega) hp
  · rw [if_neg h] at hp
    have ht : M.time < t.length := by contrapose! h; exact hsmall h
    have hd : d.length = M.time+1 := List.length_replicate
    rw [go [] d (by omega) (by simp [GGM.length_encodeTuple',hd]; omega) hp]
    have bad (arg tag : Word) (hbig : M.time < tag.length) :
        ((M.run arg).map fun w => encodeTuple [[decide (StreamCipher.dec1 w = tag)]]) =
          PMF.pure (encodeTuple [[false]]) := by
      apply Glue.map_eq_pure_of_support
      intro w hw
      have hlen := (length_dec1_le w).trans (length_le_time_of_mem M arg w hw)
      have hne : StreamCipher.dec1 w ≠ tag := fun he => by rw [he] at hlen; omega
      simp [hne]
    rw [bad _ _ (by omega),bad _ _ ht]


def limit (p : NonceMAC.Params) (T : ℕ) :=
  8*((NonceMAC.paramsWord p).length+p.keyLen+p.msgLens.sup id+p.nonceLen+T+1)+8

noncomputable def impl (p : NonceMAC.Params) (M : Machine) (hd : M.Deterministic) : Impl NonceMAC.sig where
  machine i := if i=NonceMAC.Alg.sign then M else verifier M (NonceMAC.paramsWord p) (limit p M.time)
  deterministic i _ := by
    split
    · exact hd
    · exact Carry.deterministic_carry _ _ _ _
        (deterministic_boundedM _ (guarded_shape _ (prep_shape ..).1 (prep_shape ..).2 ..).2 _)
        (Carry.deterministic_andThenLin _ _ hd (deterministic_boundedM _ (cf_dec1P ..) _))
        (deterministic_boundedM _ (cmp_shape ..).2 _)

theorem comparison (p : NonceMAC.Params) (M : Machine) (hd : M.Deterministic)
    (k m t v : Word) (hk : k.length=p.keyLen) (hm : NonceMAC.IsMsg p m) (hv : NonceMAC.IsNonce p v) :
    NonceMAC.accepts p (impl p M hd) k m t v = (NonceMAC.sign p (impl p M hd) k m v).map
      (fun u => decide (u=t)) := by
  let a := NonceMAC.paramsWord p
  let N := limit p M.time
  have bound : m.length ≤ p.msgLens.sup id := Finset.le_sup (f:=id) hm
  change v.length=p.nonceLen at hv
  have hN : N=8*(a.length+p.keyLen+p.msgLens.sup id+p.nonceLen+M.time+1)+8 := rfl
  unfold NonceMAC.accepts NonceMAC.verify NonceMAC.sign
  rw [Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl]
  change (((verifier M a N).run (encodeTuple [a,k,m,t,v])).map _).map _ = ((M.run _).map _).map _
  rw [run_verifier M a a k m t v N (by omega) (by omega) (by intro ht; simp [GGM.length_encodeTuple'];omega)]
  simp only [PMF.map_comp]
  apply congrArg (fun f => (M.run (encodeTuple [a,k,m,v])).map f)
  funext w
  simp [Function.comp_def,PRFMAC.dec1_encodeTuple_single,MAC.Accepts]

end Foundations.NonceTagVerifier
