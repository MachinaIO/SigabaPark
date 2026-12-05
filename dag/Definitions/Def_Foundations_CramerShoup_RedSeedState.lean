import Definitions.Def_Foundations_CramerShoup_RedCoordinates
import Definitions.Def_Foundations_CramerShoup_RedLocalSelect

/-! # Retaining the sampled line exponent when deriving challenge state -/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)

def seedCarryInput (r : CramerShoup.Rest) (α β γ : ℕ) (z : List Bool) :=
  encodeTuple [MultiTapeTM.frame (st C r) ++ (C.P.elt α ++ C.P.elt β ++ C.P.elt γ),ex C α,z]

def cipherCarryInput : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 19 9 (by decide)).seq <|
  (Move.takeWord 19 5 (by decide) C.P.width (by unfold Nb Sz; omega)).seq <|
  (Move.takeWord 19 3 (by decide) C.P.width (by unfold Nb Sz; omega)).seq <|
  (Move.takeWord 19 4 (by decide) C.P.width (by unfold Nb Sz; omega)).seq <|
  (Move.write 1 19 (by decide)).seq <|
  (Move.write 1 6 (by decide)).seq <|
  (Move.write 1 10 (by decide))

theorem bounded_cipherCarryInput : Bounded (fun C _ => (cipherCarryInput C).machine C) := by
  apply bounded_route; intro C
  simp only [cipherCarryInput,Move.seq,Move.read,Move.write,Move.takeWord,Route.seq,Route.read,Route.write]; decide

theorem run_cipherCarryInput (r : CramerShoup.Rest) (α β γ : ℕ) (z : List Bool)
    (hs : r.s.length = C.pH.keyLen) (hz : z.length ≤ Sz C) :
    ((cipherCarryInput C).machine C).run (encodeTuple (coordinateWords C r α β γ z true)) =
      PMF.pure (seedCarryInput C r α β γ z) := by
  have hsz : C.pH.keyLen + C.P.width + 1 ≤ Sz C := by unfold Sz; omega
  have takeElt (i : ℕ) : (C.P.elt i).take C.P.width = C.P.elt i := List.take_of_length_le (length_elt _).le
  rw [Move.run_machine]
  · simp [cipherCarryInput,seedCarryInput,coordinateWords,coordinateInput,Move.seq,Move.read,Move.takeWord,Move.write,
      inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,takeElt]
  · simp [coordinateWords,coordinateInput,st,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,length_elt,hs,nn,Nb,W,DHM.DHImpl.W]; omega
  · simp [cipherCarryInput,coordinateWords,coordinateInput,Move.seq,Move.read,Move.takeWord,Move.write,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,takeElt,st,hs,Nb,ex,length_toBits,length_elt,W,DHM.DHImpl.W] <;> omega

def kdfCarryInput : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 19 8 (by decide)).seq <|
  (Move.takeWord 19 4 (by decide) C.P.width (by unfold Nb Sz; omega)).seq <|
  (Move.takeWord 19 7 (by decide) C.P.width (by unfold Nb Sz; omega)).seq <|
  (Move.takeWord 19 3 (by decide) C.P.width (by unfold Nb Sz; omega)).seq <|
  (Move.write 1 19 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 9 (by decide))

theorem bounded_kdfCarryInput : Bounded (fun C _ => (kdfCarryInput C).machine C) := by
  apply bounded_route; intro C
  simp only [kdfCarryInput,Move.seq,Move.read,Move.write,Move.takeWord,Route.seq,Route.read,Route.write]; decide

theorem run_kdfCarryInput (r : CramerShoup.Rest) (α β γ : ℕ) (z : List Bool)
    (hs : r.s.length = C.pH.keyLen) (hz : z.length ≤ Sz C) :
    ((kdfCarryInput C).machine C).run (encodeTuple (coordinateWords C r α β γ z false)) =
      PMF.pure (seedCarryInput C r α β γ z) := by
  have hsz : C.pH.keyLen + C.P.width + 1 ≤ Sz C := by unfold Sz; omega
  have takeElt (i : ℕ) : (C.P.elt i).take C.P.width = C.P.elt i := List.take_of_length_le (length_elt _).le
  rw [Move.run_machine]
  · simp [kdfCarryInput,seedCarryInput,coordinateWords,coordinateInput,Move.seq,Move.read,Move.takeWord,Move.write,
      inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,takeElt]
  · simp [coordinateWords,coordinateInput,st,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,length_elt,hs,nn,Nb,W,DHM.DHImpl.W]; omega
  · simp [kdfCarryInput,coordinateWords,coordinateInput,Move.seq,Move.read,Move.takeWord,Move.write,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,takeElt,st,hs,Nb,ex,length_toBits,length_elt,W,DHM.DHImpl.W] <;> omega

noncomputable def seedBody := (((ddhFields C).machine C).andThenLin
  ((chain_vq C).andThenLin ((ddhPublicPack C).machine C))).andThenLin (challengeBody C)

theorem bounded_seedBody : Bounded (fun C _ => seedBody C) := by
  apply Bounded.seq (Bounded.seq (bounded_route ddhFields ?_) (Bounded.seq bounded_chain_vq ?_)) bounded_challengeBody
  · intro C; simp only [ddhFields,Move.seq,Move.read,Move.takeWord,Move.copy,Move.write,Move.literal,Route.seq,Route.read,Route.copy,Route.write,Route.literal]; decide
  · refine ⟨KMX,4, fun C t => Route.cost C t _ ?_⟩
    simp [ddhPublicPack,Route.seq,Route.copy,Route.clear,Route.write,Select.weight_one,Select.opWeight]

noncomputable def carrySeedBody := Carry.onFirst (seedBody C) (nn C)

theorem bounded_carrySeedBody : Bounded (fun C _ => carrySeedBody C) := bounded_carry bounded_seedBody

noncomputable def seedState (r : CramerShoup.Rest) (α β γ : ℕ) (z : List Bool) :=
  let v := C.P.elt β
  let w := C.P.elt γ
  let shared := pairPower C v w r.σ r.τ
  encodeTuple [encodeTuple [encodeTuple [pwK C,v,shared],CramerShoup.pkWord C α r,
    redContext C r v w,v,w,tagWord C r v w],ex C α,z]

theorem run_carrySeedBody (hv : C.P.Valid) (t α β γ : ℕ) (r : CramerShoup.Rest)
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support) (z : List Bool)
    (hz : z.length ≤ Sz C) :
    (carrySeedBody C).run (seedCarryInput C r α β γ z) = PMF.pure (seedState C r α β γ z) := by
  obtain ⟨hs,ha,hb,ha₁,hb₁,ha₂,hb₂⟩ := rest_bounds C hv t hr
  have hsz : C.pH.keyLen + C.P.width + 1 ≤ Sz C := by unfold Sz; omega
  have hpk : (CramerShoup.pkWord C α r).length ≤ 16*Sz C := by
    simp [CramerShoup.pkWord,encodeTuple_cons,encodeTuple_nil,length_elt,hs]; omega
  unfold carrySeedBody seedCarryInput
  rw [encodeTuple_cons,Carry.run_onFirst,seedBody,Machine.run_andThenLin,
    run_ddhPublicTail C hv α β γ r hs ha hb ha₁ hb₁ ha₂ hb₂,PMF.pure_bind]
  · rw [show st C r ++ encodeTuple [C.P.elt β,C.P.elt γ] = redContext C r (C.P.elt β) (C.P.elt γ) from rfl,
      run_challengeBody C hv r β γ _ hs hpk,PMF.pure_map]
    rfl
  · simp [st,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,length_elt,hs,nn,Nb,W,DHM.DHImpl.W]; omega

private theorem map3Stage {R : Type} (M N : Machine) (x : List Bool) (μ : PMF R) (D : PMF ℕ)
    (f g : R → ℕ → ℕ → ℕ → List Bool)
    (h : M.run x = μ.bind (fun r => D.bind fun a => D.bind fun b => D.map (f r a b)))
    (hN : ∀ r ∈ μ.support, ∀ a b c, N.run (f r a b c) = PMF.pure (g r a b c)) :
    (M.andThenLin N).run x = μ.bind (fun r => D.bind fun a => D.bind fun b => D.map (g r a b)) := by
  rw [Machine.run_andThenLin,h]
  simp only [PMF.bind_bind,PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  apply congrArg
  funext a
  apply congrArg
  funext b
  rw [← PMF.bind_pure_comp]
  apply congrArg
  funext c
  exact hN r hr a b c

private theorem map2Stage {R : Type} (M N : Machine) (x : List Bool) (μ : PMF R) (D : PMF ℕ)
    (f g : R → ℕ → ℕ → List Bool)
    (h : M.run x = μ.bind (fun r => D.bind fun a => D.map (f r a)))
    (hN : ∀ r ∈ μ.support, ∀ a c, N.run (f r a c) = PMF.pure (g r a c)) :
    (M.andThenLin N).run x = μ.bind (fun r => D.bind fun a => D.map (g r a)) := by
  rw [Machine.run_andThenLin,h]
  simp only [PMF.bind_bind,PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  apply congrArg
  funext a
  rw [← PMF.bind_pure_comp]
  apply congrArg
  funext c
  exact hN r hr a c

noncomputable def cipherInit (t : ℕ) := (cipherPowerSeed C t).andThenLin
  (((cipherCarryInput C).machine C).andThenLin (carrySeedBody C))

theorem bounded_cipherInit : Bounded cipherInit :=
  Bounded.seq bounded_cipherPowerSeed (Bounded.seq bounded_cipherCarryInput bounded_carrySeedBody)

theorem run_cipherInit (hv : C.P.Valid) (t : ℕ) (x : List Bool) :
    let D := NumberKit.expSampler C.P.q t
    (cipherInit C t).run x = (CramerShoup.restLaw C D).bind fun r =>
      D.bind fun α => D.bind fun β => D.map fun γ => seedState C r α β γ [] := by
  apply map3Stage (cipherPowerSeed C t) (((cipherCarryInput C).machine C).andThenLin (carrySeedBody C))
    x _ _ (fun r a b g => encodeTuple (coordinateWords C r a b g [] true)) _ (run_cipherPowerSeed C hv t x)
  intro r hr α β γ
  rw [Machine.run_andThenLin,run_cipherCarryInput C r α β γ [] (rest_bounds C hv t hr).1 (by simp),PMF.pure_bind]
  exact run_carrySeedBody C hv t α β γ r hr [] (by simp)

noncomputable def kdfInit (t : ℕ) := (kdfPowerSeed C t).andThenLin
  (((kdfCarryInput C).machine C).andThenLin (carrySeedBody C))

theorem bounded_kdfInit : Bounded kdfInit :=
  Bounded.seq bounded_kdfPowerSeed (Bounded.seq bounded_kdfCarryInput bounded_carrySeedBody)

theorem run_kdfInit (hv : C.P.Valid) (t β : ℕ) (z : List Bool) (hz : z.length = C.pK.zLen) :
    let D := NumberKit.expSampler C.P.q t
    (kdfInit C t).run (encodeTuple [pwK C,C.P.elt β,z]) = (CramerShoup.restLaw C D).bind fun r =>
      D.bind fun α => D.map fun γ => seedState C r α β γ z := by
  have zl : C.pK.zLen ≤ (pwK C).length := by simp [pwK,KDF.paramsWord,encodeTuple_cons,encodeTuple_nil,unary]; omega
  have zbound : z.length ≤ Sz C := by unfold Sz; omega
  apply map2Stage (kdfPowerSeed C t) (((kdfCarryInput C).machine C).andThenLin (carrySeedBody C))
    _ _ _ (fun r a g => encodeTuple (coordinateWords C r a β g z false)) _ (run_kdfPowerSeed C hv t β z hz)
  intro r hr α γ
  rw [Machine.run_andThenLin,run_kdfCarryInput C r α β γ z (rest_bounds C hv t hr).1 zbound,PMF.pure_bind]
  exact run_carrySeedBody C hv t α β γ r hr z zbound

end Foundations.CSM
