import Definitions.Def_Foundations_CramerShoup_EncRoutes
import Definitions.Def_Foundations_CramerShoup_Pipeline

/-!
# Cramer–Shoup encryption

The machine samples the exponent, computes the public group powers, evaluates
the keyed hash and KDF, invokes symmetric encryption and packs the ciphertext.
Every saved field is retained by a framed carry machine across component calls.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open ElGamalM
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)

theorem pureStage {M N : Machine} {x y : List Bool} (h : M.run x = PMF.pure y) :
    (M.andThenLin N).run x = N.run y := by rw [Machine.run_andThenLin, h, PMF.pure_bind]

noncomputable def encPost : Machine :=
  ((encFinish C).machine C)

noncomputable def encDem : Machine :=
  ((encCipher C).machine C).andThenLin
    ((normCall C (C.e.machine AE.Alg.enc)).andThenLin
    ((encPost C)))

noncomputable def encKey : Machine :=
  ((encKdf C).machine C).andThenLin
    ((normCall C (C.h.machine KDF.Alg.eval)).andThenLin
    ((encDem C)))

noncomputable def encHashed : Machine :=
  ((encMix C).machine C).andThenLin
    ((groupM C).andThenLin
    (((encTag C).machine C).andThenLin
    ((groupM C).andThenLin
    (((encShared C).machine C).andThenLin
    ((groupM C).andThenLin
    ((encKey C)))))))

noncomputable def encDigest : Machine :=
  ((encHash C).machine C).andThenLin
    ((normCall C (C.hH.machine TCRHash.Alg.hash)).andThenLin
    ((encHashed C)))

noncomputable def encBody : Machine :=
  ((encStart C).machine C).andThenLin
    ((groupM C).andThenLin
    (((encSecond C).machine C).andThenLin
    ((groupM C).andThenLin
    ((encDigest C)))))

noncomputable def encryptM (t : ℕ) : Machine := (drawM C t).andThenLin (encBody C)

theorem bounded_encPost : Bounded (fun C _ => encPost C) :=
  (bounded_route encFinish encFinish_weight)

theorem bounded_encDem : Bounded (fun C _ => encDem C) :=
  Bounded.seq (bounded_route encCipher encCipher_weight) (Bounded.seq (bounded_normCall (fun C => C.e.machine AE.Alg.enc) (fun C t => (component_costs C t).2.2.1)) (bounded_encPost))

theorem bounded_encKey : Bounded (fun C _ => encKey C) :=
  Bounded.seq (bounded_route encKdf encKdf_weight) (Bounded.seq (bounded_normCall (fun C => C.h.machine KDF.Alg.eval) (fun C t => (component_costs C t).2.1)) (bounded_encDem))

theorem bounded_encHashed : Bounded (fun C _ => encHashed C) :=
  Bounded.seq (bounded_route encMix encMix_weight) (Bounded.seq bounded_group (Bounded.seq (bounded_route encTag encTag_weight) (Bounded.seq bounded_group (Bounded.seq (bounded_route encShared encShared_weight) (Bounded.seq bounded_group (bounded_encKey))))))

theorem bounded_encDigest : Bounded (fun C _ => encDigest C) :=
  Bounded.seq (bounded_route encHash encHash_weight) (Bounded.seq (bounded_normCall (fun C => C.hH.machine TCRHash.Alg.hash) (fun C t => (component_costs C t).1)) (bounded_encHashed))

theorem bounded_encBody : Bounded (fun C _ => encBody C) :=
  Bounded.seq (bounded_route encStart encStart_weight) (Bounded.seq bounded_group (Bounded.seq (bounded_route encSecond encSecond_weight) (Bounded.seq bounded_group (bounded_encDigest))))

theorem bounded_encrypt : Bounded encryptM := Bounded.seq bounded_draw bounded_encBody

theorem small_elt (a : ℕ) : (C.P.elt a).length ≤ Sz C := (length_elt a).le.trans (by have := width_le_Sz C; omega)

theorem small_ex (a : ℕ) : (ex C a).length ≤ Sz C := (length_toBits _ _).le.trans (width_le_Sz C)

theorem run_encDem (k v w z m : List Bool) (hk : k.length ≤ Sz C) (hv : v.length ≤ Sz C)
    (hw : w.length ≤ Sz C) (hz : z.length ≤ Sz C) (hm : m.length ≤ Sz C) :
    (encDem C).run (encodeTuple [k,v,w,z,m]) = (AE.enc C.pC C.e k m).map fun c =>
      encodeTuple [encodeTuple [v,w,z,c]] := by
  rw [encDem, pureStage (run_encCipher C _ _ _ _ _ hk hv hw hz hm), Machine.run_andThenLin,
    run_normCall C _ (encodeTuple [pwC C,k,m]) [v,w,z], cipher_raw, PMF.bind_map, ← PMF.bind_pure_comp]
  · apply Cslib.Probability.PMF.bind_congr_on_support
    intro c hc
    rw [← cipher_raw] at hc
    have hl := decoded_length _ _ _ hc
    have he : Te C ≤ Sz C := by unfold Sz; omega
    exact run_encFinish C c v w z (hl.trans he) hv hw hz
  · have hp : (pwC C).length ≤ Sz C := by unfold Sz; omega
    have hp0 : 1 ≤ Sz C := by unfold Sz; omega
    simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn,Nb]; omega
  · change Te C ≤ Nb C
    unfold Nb Sz; omega

theorem run_encKey (v w z tag m : List Bool) (hv : v.length ≤ Sz C) (hw : w.length ≤ Sz C)
    (hz : z.length ≤ Sz C) (ht : tag.length ≤ Sz C) (hm : m.length ≤ Sz C) :
    (encKey C).run (encodeTuple [z,v,w,tag,m]) = (KDF.eval C.pK C.h v z).bind fun k =>
      (AE.enc C.pC C.e k m).map fun c => encodeTuple [encodeTuple [v,w,tag,c]] := by
  rw [encKey, pureStage (run_encKdf C _ _ _ _ _ hz hv hw ht hm), Machine.run_andThenLin,
    run_normCall C _ (encodeTuple [pwK C,v,z]) [v,w,tag,m], kdf_raw, PMF.bind_map]
  · apply Cslib.Probability.PMF.bind_congr_on_support
    intro k hk
    rw [← kdf_raw] at hk
    have hl := decoded_length _ _ _ hk
    have hK : Tk C ≤ Sz C := by unfold Sz; omega
    exact run_encDem C k v w tag m (hl.trans hK) hv hw ht hm
  · have hp : (pwK C).length ≤ Sz C := by unfold Sz; omega
    have hp0 : 1 ≤ Sz C := by unfold Sz; omega
    simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn,Nb]; omega
  · change Tk C ≤ Nb C
    unfold Nb Sz; omega

theorem tuple_small {xs : List (List Bool)} (hs : ∀ x ∈ xs, x.length ≤ Sz C) (hc : xs.length ≤ 32) :
    (encodeTuple xs).length ≤ nn C := by
  have h : (encodeTuple xs).length ≤ xs.length*(2*Sz C+1) := by
    clear hc
    induction xs with
    | nil => simp [Prog.encodeTuple_nil]
    | cons w xs ih =>
      have hw := hs w (by simp)
      have ht := ih (fun x hx => hs x (by simp [hx]))
      simp only [Prog.encodeTuple_cons, List.length_append, Prog.length_frame, List.length_cons]
      rw [Nat.succ_mul xs.length (2*Sz C+1)]
      omega
  have hh := Nat.mul_le_mul_right (2*Sz C+1) hc
  have h1 : 1 ≤ Sz C := by unfold Sz; omega
  unfold nn Nb; omega

theorem group_step (hv : C.P.Valid) (s b : ℕ) (exp : List Bool) (save : List (List Bool))
    (he : exp.length ≤ Sz C) (hs : ∀ x ∈ save, x.length ≤ Sz C) (hn : save.length ≤ 29) :
    (groupM C).run (encodeTuple (C.P.elt s :: C.P.elt b :: exp :: save)) =
      PMF.pure (encodeTuple (C.P.elt (s+b*val exp) :: save)) := by
  apply run_groupTuple C hv
  · have := width_le_Sz C; unfold Nb; omega
  · apply tuple_small C
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact small_elt C _
      · exact small_elt C _
      · exact he
      · exact hs _ hx
    · simp; omega

theorem run_encHashed (hv : C.P.Valid) (a b b1 b2 beta : ℕ) (hb : beta < C.P.q)
    (d m : List Bool) (hd : d.length ≤ Sz C) (hm : m.length ≤ Sz C) :
    (encHashed C).run (encodeTuple [d,C.P.elt beta,C.P.elt (a*beta % C.P.q),
      C.P.elt b,C.P.elt b1,C.P.elt b2,m,ex C beta]) =
    (KDF.eval C.pK C.h (C.P.elt beta) (C.P.elt (b*beta % C.P.q))).bind fun k =>
      (AE.enc C.pC C.e k m).map fun c => encodeTuple [encodeTuple [C.P.elt beta,C.P.elt (a*beta % C.P.q),
        C.P.elt ((b1+(val d % C.P.q)*b2)*beta % C.P.q),c]] := by
  let v := C.P.elt beta
  let w := C.P.elt (a*beta % C.P.q)
  let e := ex C beta
  let u := b1+b2*val d
  have hvL : v.length ≤ Sz C := small_elt C _
  have hwL : w.length ≤ Sz C := small_elt C _
  have heL : e.length ≤ Sz C := small_ex C _
  have he : val e = beta := val_ex C hv hb
  have first := group_step C hv b1 b2 d [v,w,C.P.elt b,m,e] hd
    (by simp [hvL,hwL,heL,hm,small_elt]) (by simp)
  have second := group_step C hv 0 u e [v,w,C.P.elt b,m,e] heL
    (by simp [hvL,hwL,heL,hm,small_elt]) (by simp)
  have third := group_step C hv 0 b e [v,w,C.P.elt (u*beta),m] heL
    (by simp [hvL,hwL,hm,small_elt]) (by simp)
  simp only [Nat.zero_add,he] at second third
  have tagEq : C.P.elt (u*beta) = C.P.elt ((b1+(val d % C.P.q)*b2)*beta % C.P.q) := by
    rw [← elt_mod_q hv (u*beta)]
    congr 1
    unfold u
    rw [Nat.mul_comm b2]
    exact ((Nat.ModEq.refl b1).add ((Nat.mod_modEq _ _).symm.mul (Nat.ModEq.refl b2))).mul (Nat.ModEq.refl beta)
  rw [encHashed, pureStage (run_encMix C _ _ _ _ _ _ _ _ hd hvL hwL (small_elt _ _) (small_elt _ _)
    (small_elt _ _) hm heL), pureStage first, pureStage (run_encTag C _ _ _ _ _ _ (small_elt C u)
    hvL hwL (small_elt _ _) hm heL), pureStage second, pureStage (run_encShared C _ _ _ _ _ _
    (small_elt C _) hvL hwL (small_elt _ _) hm heL), pureStage third,
    run_encKey C v w _ _ m hvL hwL (small_elt _ _) (small_elt _ _) hm, tagEq, elt_mod_q hv (b*beta)]

theorem run_encDigest (hv : C.P.Valid) (a beta : ℕ) (r : CramerShoup.Rest) (m : List Bool)
    (hb : beta < C.P.q) (hs : r.s.length ≤ Sz C) (hm : m.length ≤ Sz C) :
    let v := C.P.elt beta
    let w := C.P.elt (a*beta % C.P.q)
    let b := CramerShoup.hE C a r
    let b1 := CramerShoup.h1E C a r
    let b2 := CramerShoup.h2E C a r
    (encDigest C).run (encodeTuple [w,v,C.P.elt b,C.P.elt b1,C.P.elt b2,m,r.s,ex C beta]) =
      (CramerShoup.csEnc C a r beta m).map (fun c => encodeTuple [c]) := by
  intro v w b b1 b2
  let d := CramerShoup.dig C r.s (encodeTuple [v,w])
  have hd : d.length ≤ Sz C := (digest_length C _ _ _).trans (by unfold Sz; omega)
  rw [encDigest, pureStage (run_encHash C _ _ _ _ _ _ _ _ (small_elt _ _) (small_elt _ _)
    (small_elt _ _) (small_elt _ _) (small_elt _ _) hm hs (small_ex _ _)), Machine.run_andThenLin,
    run_normCall C _ (encodeTuple [pwH C,r.s,encodeTuple [v,w]]) [v,w,C.P.elt b,C.P.elt b1,C.P.elt b2,m,ex C beta],
    hash_raw, PMF.pure_map, PMF.pure_bind, run_encHashed C hv a b b1 b2 beta hb d m hd hm]
  · simp only [CramerShoup.csEnc, CramerShoup.rhoOf, digestVal_eq, PMF.map_bind, PMF.map_comp]; rfl
  · have hp : (pwH C).length ≤ Sz C := by unfold Sz; omega
    have he := small_ex C beta
    have hw := width_le_Sz C
    simp [v,w, Prog.encodeTuple_cons, Prog.encodeTuple_nil, length_elt, nn,Nb]; omega
  · change Th C ≤ Nb C; unfold Nb Sz; omega

theorem run_encBody (hv : C.P.Valid) (a beta : ℕ) (r : CramerShoup.Rest) (m : List Bool)
    (hb : beta < C.P.q) (hs : r.s.length ≤ Sz C) (hm : m.length ≤ Sz C) :
    (encBody C).run (encodeTuple [pwE C,CramerShoup.pkWord C a r,m,ex C beta]) =
      (CramerShoup.csEnc C a r beta m).map (fun c => encodeTuple [c]) := by
  let b := C.P.elt (CramerShoup.hE C a r)
  let b1 := C.P.elt (CramerShoup.h1E C a r)
  let b2 := C.P.elt (CramerShoup.h2E C a r)
  let e := ex C beta
  have hbl : b.length ≤ Sz C := small_elt _ _
  have hb1 : b1.length ≤ Sz C := small_elt _ _
  have hb2 : b2.length ≤ Sz C := small_elt _ _
  have hel : e.length ≤ Sz C := small_ex _ _
  have he : val e = beta := val_ex C hv hb
  have first := group_step C hv 0 1 e [C.P.elt a,b,b1,b2,m,r.s,e] hel
    (by simp [small_elt,hbl,hb1,hb2,hm,hs,hel]) (by simp)
  have second := group_step C hv 0 a e [C.P.elt beta,b,b1,b2,m,r.s,e] hel
    (by simp [small_elt,hbl,hb1,hb2,hm,hs,hel]) (by simp)
  simp only [Nat.zero_add,Nat.one_mul,he] at first second
  rw [encBody, CramerShoup.pkWord, pureStage (run_encStart C _ _ _ _ _ _ _ hs (small_elt _ _)
    hbl hb1 hb2 hm hel), pureStage first, pureStage (run_encSecond C _ _ _ _ _ _ _ _
    (small_elt _ _) (small_elt _ _) hbl hb1 hb2 hm hs hel), pureStage second]
  simpa only [elt_mod_q hv] using run_encDigest C hv a beta r m hb hs hm

theorem run_encryptM (hv : C.P.Valid) (t a : ℕ) (r : CramerShoup.Rest) (m : List Bool)
    (hs : r.s.length = C.pH.keyLen) (hm : PKE.IsMsg C.p m) :
    (encryptM C t).run (encodeTuple [pwE C,CramerShoup.pkWord C a r,m]) =
      ((NumberKit.expSampler C.P.q t).bind fun beta => CramerShoup.csEnc C a r beta m).map
        (fun c => encodeTuple [c]) := by
  have hmL : m.length ≤ Sz C := (le_length_encFinset hm).trans (by unfold Sz; omega)
  have hsL : r.s.length ≤ Sz C := by rw [hs]; unfold Sz; omega
  have hx : (encodeTuple [pwE C,CramerShoup.pkWord C a r,m]).length ≤ nn C := by
    have hp : (pwE C).length ≤ Sz C := by unfold Sz; omega
    have hw := width_le_Sz C
    simp [CramerShoup.pkWord, Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn,Nb,length_elt]; omega
  rw [encryptM, Machine.run_andThenLin, run_drawM C hv _ _ hx, PMF.bind_map, PMF.map_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro beta hb
  simpa only [Function.comp_apply, Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.append_nil, List.append_assoc]
    using run_encBody C hv a beta r m (DHM.DHImpl.mem_support_expSampler hv.2.1.pos hb) hsL hmL

end Foundations.CSM
