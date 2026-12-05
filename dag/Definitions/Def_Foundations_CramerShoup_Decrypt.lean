import Definitions.Def_Foundations_CramerShoup_DecRoutes
import Definitions.Def_Foundations_CramerShoup_DecValue
import Definitions.Def_Foundations_CramerShoup_DecCalls
import Definitions.Def_Foundations_CramerShoup_ExponentChain

/-! # Cramer–Shoup decryption on arbitrary ciphertexts -/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable (C : CramerShoup.Comp)

noncomputable def decAfterHash := (chain_vq C).andThenLin (((decCheck C).machine C).andThenLin (decKey C))
theorem bounded_decAfterHash : Bounded (fun C _ => decAfterHash C) :=
  Bounded.seq (bounded_chain_vq) (Bounded.seq (bounded_route decCheck decCheck_weight) (bounded_decKey))
theorem det_decAfterHash : (decAfterHash C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (det_chain_vq C) (Carry.deterministic_andThenLin _ _ (Route.deterministic C _) (deterministic_decKey C))

noncomputable def decDigest := ((decHash C).machine C).andThenLin ((normCall C (C.hH.machine TCRHash.Alg.hash)).andThenLin (decAfterHash C))
theorem bounded_decDigest : Bounded (fun C _ => decDigest C) :=
  Bounded.seq (bounded_route decHash decHash_weight) (Bounded.seq (bounded_normCall _ (fun C t => (component_costs C t).1)) (bounded_decAfterHash))
theorem det_decDigest : (decDigest C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Route.deterministic C _) (Carry.deterministic_andThenLin _ _ (deterministic_normCall C _ (C.hH.deterministic _ rfl)) (det_decAfterHash C))

noncomputable def decBody := ((decStart C).machine C).andThenLin ((canonM C).andThenLin (((decSwap C).machine C).andThenLin ((canonM C).andThenLin (decDigest C))))
theorem bounded_decBody : Bounded (fun C _ => decBody C) :=
  Bounded.seq (bounded_route decStart decStart_weight) (Bounded.seq (bounded_canon) (Bounded.seq (bounded_route decSwap decSwap_weight) (Bounded.seq (bounded_canon) (bounded_decDigest))))
theorem det_decBody : (decBody C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Route.deterministic C _) (Carry.deterministic_andThenLin _ _ (deterministic_canon C) (Carry.deterministic_andThenLin _ _ (Route.deterministic C _) (Carry.deterministic_andThenLin _ _ (deterministic_canon C) (det_decDigest C))))

noncomputable def decryptM := (clipM C).andThenLin (decBody C)
theorem bounded_decryptM : Bounded (fun C _ => decryptM C) :=
  Bounded.seq (⟨KMX,4,fun C t => Route.cost C t _ (by change 7 ≤ 1000; decide)⟩) (bounded_decBody)
theorem det_decryptM : (decryptM C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Route.deterministic C _) (det_decBody C)


theorem small_power (s b e : List Bool) : (powerWord C s b e).length ≤ Sz C :=
  (length_toBits _ _).le.trans (by have := width_le_Sz C; omega)

theorem small_canon (x : List Bool) : (canon C x).length ≤ Sz C :=
  (canon_length C _).le.trans (by have := width_le_Sz C; omega)

theorem run_decAfterHash (hv : C.P.Valid) (r : CramerShoup.Rest) (ct : List Bool)
    (hx : ct.length ≤ 16*Sz C) :
    let v := DV C ct
    let w := DW C ct
    let dig := CramerShoup.dig C r.s (encodeTuple [v,w])
    (decAfterHash C).run (encodeTuple [dig,v,w,ex C r.σ,ex C r.τ,ex C r.σ₁,ex C r.τ₁,ex C r.σ₂,ex C r.τ₂,rawC C ct,ct]) =
      (checkedDec C r ct).map (fun x => encodeTuple [x]) := by
  classical
  intro v w dig
  let c := rawC C ct
  let a := ex C r.σ
  let b := ex C r.τ
  let a1 := ex C r.σ₁
  let b1 := ex C r.τ₁
  let a2 := ex C r.σ₂
  let b2 := ex C r.τ₂
  have hd : dig.length ≤ Sz C := (digest_length C _ _ _).trans (by unfold Sz; omega)
  have hv' : v.length ≤ Sz C := small_canon C _
  have hw' : w.length ≤ Sz C := small_canon C _
  have hc : c.length ≤ Sz C := (raw_lengths C ct).2.2.trans (by unfold Sz; omega)
  have hs : Fits C [dig,v,w,a,b,a1,b1,a2,b2,c,ct] := by
    intro x hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hx | (have := small_ex C r.σ; simp only [a,b,a1,b1,a2,b2,ex,length_toBits] at *; omega)
  have hchain := run_chain C hv dig v w a b a1 b1 a2 b2 c ct (residue_canon C hv _) (residue_canon C hv _) hs
  let vq := powerWord C (C.P.elt 0) v (ex C C.P.q)
  let wq := powerWord C (C.P.elt 0) w (ex C C.P.q)
  let v0 := powerWord C (C.P.elt 0) v a
  let z := powerWord C v0 w b
  let v1 := powerWord C (C.P.elt 0) v a1
  let h1 := powerWord C v1 w b1
  let v2 := powerWord C (C.P.elt 0) v a2
  let h2 := powerWord C v2 w b2
  let tag := powerWord C h1 h2 dig
  change _ = PMF.pure (encodeTuple [tag,h2,v2,h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct]) at hchain
  rw [decAfterHash,pureStage hchain,pureStage (run_decCheck C tag h2 v2 h1 v1 z v0 wq vq dig v w a b a1 b1 a2 b2 c ct
    (small_power C _ _ _) (small_power C _ _ _) (small_power C _ _ _) (small_power C _ _ _) (small_power C _ _ _) (small_power C _ _ _) (small_power C _ _ _) (small_power C _ _ _) (small_power C _ _ _) hd hv' hw' (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) hc hx),
    run_decKey C _ _ _ _ hv' (small_power C _ _ _) hc]
  simp only [decide_eq_true_eq]
  by_cases g : gate C r ct
  · have e : vq = C.P.elt 0 ∧ wq = C.P.elt 0 ∧ ct = encodeTuple [v,w,tag,c] := g
    rw [if_pos e,checkedDec,if_pos g]
    rfl
  · have e : ¬ (vq = C.P.elt 0 ∧ wq = C.P.elt 0 ∧ ct = encodeTuple [v,w,tag,c]) := g
    rw [if_neg e,checkedDec,if_neg g,PMF.pure_map]

theorem run_decDigest (hv : C.P.Valid) (r : CramerShoup.Rest) (ct : List Bool)
    (hx : ct.length ≤ 16*Sz C) (hs : r.s.length ≤ Sz C) :
    let v := DV C ct
    let w := DW C ct
    (decDigest C).run (encodeTuple [w,v,r.s,ex C r.σ,ex C r.τ,ex C r.σ₁,ex C r.τ₁,ex C r.σ₂,ex C r.τ₂,rawC C ct,ct]) =
      (checkedDec C r ct).map (fun x => encodeTuple [x]) := by
  intro v w
  have h1 : 1 ≤ Sz C := by unfold Sz; omega
  have hp : (pwH C).length ≤ Sz C := by unfold Sz; omega
  have he := small_ex C 0
  have hv' : v.length ≤ Sz C := small_canon C _
  have hw' : w.length ≤ Sz C := small_canon C _
  have hc : (rawC C ct).length ≤ Sz C := (raw_lengths C ct).2.2.trans (by unfold Sz; omega)
  rw [decDigest,pureStage (run_decHash C _ _ _ _ _ _ _ _ _ _ _ hw' hv' hs (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) hc hx),Machine.run_andThenLin,
    run_normCall C _ (encodeTuple [pwH C,r.s,encodeTuple [v,w]]) [v,w,ex C r.σ,ex C r.τ,ex C r.σ₁,ex C r.τ₁,ex C r.σ₂,ex C r.τ₂,rawC C ct,ct],hash_raw,PMF.pure_map,PMF.pure_bind]
  · exact run_decAfterHash C hv r ct hx
  · simp only [Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.length_append,Prog.length_frame,List.length_nil,nn,Nb,ex,length_toBits] at *; omega
  · change Th C ≤ Nb C; unfold Nb Sz; omega

theorem run_decBody (hv : C.P.Valid) (r : CramerShoup.Rest) (ct : List Bool)
    (hct : ct.length ≤ ciphertextBound C) (hs : r.s.length = C.pH.keyLen) :
    (decBody C).run (decInput C r ct) = (checkedDec C r ct).map (fun x => encodeTuple [x]) := by
  have hx : ct.length ≤ 16*Sz C := by unfold ciphertextBound at hct; unfold Sz; omega
  obtain ⟨hv0,hw0,hc⟩ := raw_lengths C ct
  have h1 := width_le_Sz C
  have hs' : r.s.length ≤ Sz C := by rw [hs]; unfold Sz; omega
  have hc' : (rawC C ct).length ≤ Sz C := hc.trans (by unfold Sz; omega)
  have he := small_ex C 0
  have hcan := small_canon C (rawV C ct)
  let v := DV C ct
  have hv' : v.length ≤ Sz C := small_canon C _
  rw [decBody,decInput,st,pureStage (run_decStart C _ _ _ _ _ _ _ _ hs' (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) hx),
    pureStage (run_canonM C hv (rawV C ct) _ (by unfold Nb; omega) ?_),
    pureStage (run_decSwap C (canon C (rawV C ct)) (rawW C ct) _ _ _ _ _ _ _ _ _ hv' (hw0.trans hx) hs' (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) (small_ex C _) hc' hx),
    pureStage (run_canonM C hv (rawW C ct) _ (by unfold Nb; omega) ?_)]
  · exact run_decDigest C hv r ct hx hs'
  all_goals simp only [Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.length_append,Prog.length_frame,List.length_nil,nn,Nb,ex,length_toBits] at * <;> omega

theorem run_decryptM (hv : C.P.Valid) (t : ℕ) (r : CramerShoup.Rest)
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support) (ct : List Bool) :
    (decryptM C).run (decInput C r ct) = (CramerShoup.csDec C r ct).map (fun x => encodeTuple [x]) := by
  obtain ⟨hs,ha,hb,h1,h2,h3,h4⟩ := rest_bounds C hv t hr
  rw [decryptM,pureStage (run_clipM C r ct hs)]
  by_cases hx : ct.length ≤ ciphertextBound C
  · rw [if_pos hx,run_decBody C hv r ct hx hs,checkedDec_eq C hv r ct ha hb h1 h2 h3 h4]
  · rw [if_neg hx, dummyInput,run_decBody C hv _ [] (by simp) (by simp [dummyRest]),
      checkedDec_eq C hv _ [] hv.2.1.pos hv.2.1.pos hv.2.1.pos hv.2.1.pos hv.2.1.pos hv.2.1.pos,
      dec_empty,csDec_reject_long C hv r (by omega)]

end Foundations.CSM
