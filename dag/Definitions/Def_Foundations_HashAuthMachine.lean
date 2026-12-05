import Definitions.Def_Foundations_HashAuthTape

/-! # The one-time MAC of a prediction-universal hash (Boneh–Shoup 7.12)
The verification input length guard rejects by comparing with a word longer than
any possible decoded digest. This covers malformed hash outputs and arbitrary tag lengths.
-/
namespace Foundations.HashAuthMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM HashAuthTape

def params (bits : ℕ) (p : UHF.BoundParams) : MAC.Params := ⟨bits,p.keyLen,p.msgLens⟩

def limit (a b : Word) (k m t : ℕ) := 8*(a.length+b.length+k+m+t+1)+8

def sentinel (T : ℕ) : Word := List.replicate (T+1) false

def decodeP (T : ℕ) : Prog 42 := dec1P 0 41 1 2 3 4 5 T

noncomputable def decoded (M : Machine) : Machine :=
  M.andThenLin (boundedM (decodeP M.time) M.time)

theorem run_decoded (M : Machine) (x : Word) :
    (decoded M).run x = (M.run x).map StreamCipher.dec1 := by
  rw [decoded,Machine.run_andThenLin,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have h := length_le_time_of_mem M x w hw
  unfold decodeP
  rw [run_boundedM _ (lf_dec1P ..) (cf_dec1P ..),List.take_of_length_le (by omega)]
  rw [run_dec1P (by constructor <;> decide) _ _ (by simp [inputStore])
    (by simp [inputStore]) (by simp [inputStore]) (by simpa [inputStore] using h)]
  simp [inputStore]

noncomputable def signer (M : Machine) (a b : Word) (N : ℕ) : Machine :=
  (boundedM (signP a b N) N).andThenLin M

noncomputable def verifier (M : Machine) (b : Word) (N : ℕ) : Machine :=
  Carry.carry (guarded (prepP b N) N (encodeTuple [[],sentinel M.time])) (decoded M)
    (boundedM (compareP N) (8*N+8)) (32*N+32)

theorem run_verifier (M : Machine) (a b k m t : Word) (N : ℕ)
    (hb : b.length ≤ N) (hT : M.time+1 ≤ N)
    (hsmall : t.length ≤ M.time → (encodeTuple [a,k,m,t]).length ≤ N) :
    (verifier M b N).run (encodeTuple [a,k,m,t]) =
      ((M.run (encodeTuple [b,k,m])).map fun w =>
        encodeTuple [[decide (StreamCipher.dec1 w = t)]]) := by
  let x := encodeTuple [a,k,m,t]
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
  · have h' : (encodeTuple [a,k,m,t]).length ≤ N := h
    simp [x, h',prep_out _ _ _ _ _ _ hb h'] at hp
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

noncomputable def impl (bits : ℕ) (p : UHF.BoundParams) (I : Impl UHF.sig) : Impl MAC.sig :=
  let M := I.machine UHF.Alg.hash
  let a := MAC.paramsWord (params bits p)
  let b := UHF.boundParamsWord p
  let N := limit a b p.keyLen (p.msgLens.sup id) M.time
  { machine := fun i => if i = MAC.Alg.sign then signer M a b N else verifier M b N
    deterministic := by
      intro i hi
      split
      next he => subst i; contradiction
      next =>
        exact Carry.deterministic_carry _ _ _ _
          (deterministic_boundedM _ (guarded_shape _ (prep_shape ..).1 (prep_shape ..).2 ..).2 _)
          (Carry.deterministic_andThenLin _ _ (I.deterministic _ rfl)
            (deterministic_boundedM _ (cf_dec1P ..) _))
          (deterministic_boundedM _ (cmp_shape ..).2 _) }

theorem laws (bits : ℕ) (p : UHF.BoundParams) (I : Impl UHF.sig)
    (k m : Word) (hk : k.length = p.keyLen) (hm : UHF.IsMsg p.msgLens m) :
    MAC.sign (params bits p) (impl bits p I) k m = UHF.hash I (UHF.boundParamsWord p) k m ∧
    ∀ t, MAC.accepts (params bits p) (impl bits p I) k m t =
      (UHF.hash I (UHF.boundParamsWord p) k m).map fun u => decide (u=t) := by
  let M := I.machine UHF.Alg.hash
  let a := MAC.paramsWord (params bits p)
  let b := UHF.boundParamsWord p
  let N := limit a b p.keyLen (p.msgLens.sup id) M.time
  have hml : m.length ≤ p.msgLens.sup id := Finset.le_sup (f := id) hm
  have hN : N = 8*(a.length+b.length+p.keyLen+p.msgLens.sup id+M.time+1)+8 := rfl
  constructor
  · unfold MAC.sign UHF.hash
    rw [Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl]
    change ((signer M a b N).run (encodeTuple [a,k,m])).map _ = _
    have h3 : (encodeTuple [a,k,m]).length ≤ N := by simp [GGM.length_encodeTuple']; omega
    have h2 : (encodeTuple [k,m]).length ≤ N := by simp [GGM.length_encodeTuple']; omega
    rw [signer,Machine.run_andThenLin,run_boundedM _ (sign_shape ..).1 (sign_shape ..).2,
      List.take_of_length_le (by omega),sign_out _ _ _ _ _ h2,PMF.pure_bind]
  · intro t
    unfold MAC.accepts MAC.verify UHF.hash
    rw [Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl]
    change (((verifier M b N).run (encodeTuple [a,k,m,t])).map _).map _ = _
    rw [run_verifier _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro ht; simp [GGM.length_encodeTuple']; omega)]
    simp only [PMF.map_comp]
    apply congrArg (fun f => (M.run (encodeTuple [b,k,m])).map f)
    funext w
    simp [Function.comp_def,PRFMAC.dec1_encodeTuple_single,MAC.Accepts]

end Foundations.HashAuthMachine
