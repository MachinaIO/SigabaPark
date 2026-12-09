import Definitions.Def_Foundations_ElGamal_Reduction
import Definitions.Def_Foundations_TDFExchange_Routing
import Definitions.Def_Foundations_SchnorrID_LawsVoid

/-! # Two-message exchange from the four machines of a trapdoor function -/
set_option maxHeartbeats 180000
namespace Foundations.TDFExchange
open SigabaNeo SigabaNeo.Tape Cslib
variable (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig)
def budget := (TDF.paramsWord p).length+(KeyExchange.paramsWord q).length+TDF.cost I+1
local notation "b" => budget p q I
local notation "tp" => TDF.paramsWord p
local notation "kp" => KeyExchange.paramsWord q

theorem bounds : (tp).length ≤ b ∧ (kp).length ≤ b ∧ ∀ i, (I.machine i).cost ≤ b := by
  unfold budget TDF.cost Machine.cost
  refine ⟨by omega,by omega,?_⟩
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide +revert) with rfl|rfl|rfl|rfl <;> simp only [TDF.Alg.keyGen,TDF.Alg.eval,TDF.Alg.invert,TDF.Alg.samp] <;> omega

theorem rawBound (i : TDF.Alg) (arg x : List Bool) (h : x ∈ ((I.machine i).run arg).support) :
    x.length ≤ b := (ElGamalR.length_le_time_of_mem_run _ _ _ h).trans
      ((Nat.le_add_right _ _).trans ((bounds p q I).2.2 i))

noncomputable def norm (i : TDF.Alg) := (I.machine i).andThenLin (router (unbox b))
noncomputable def tailM : Machine := (router (evaluate b tp).block).andThenLin (Carry.onFirst (norm p q I TDF.Alg.eval) (cap b))
noncomputable def bob := (router (sample b tp).block).andThenLin
  ((Carry.onFirst (norm p q I TDF.Alg.samp) (cap b)).andThenLin (tailM p q I))

noncomputable def impl : Impl KeyExchange.sig where
  machine i := if i = KeyExchange.Alg.alice1 then (router (first b tp).block).andThenLin (I.machine TDF.Alg.keyGen)
    else if i = KeyExchange.Alg.bob then bob p q I else
      (router (two b tp).block).andThenLin (I.machine TDF.Alg.invert)
  deterministic i h := by exfalso; revert h; unfold KeyExchange.sig; split_ifs <;> simp

noncomputable def attacker (A : Machine) := (router (two b kp).block).andThenLin A

theorem norm_run (i : TDF.Alg) (arg : List Bool) :
    (norm p q I i).run arg = ((I.machine i).run arg).map StreamCipher.dec1 := by
  rw [norm,Machine.run_andThenLin,← PMF.bind_pure_comp]
  apply Schnorr.bind_congr_on_support
  intro w hw
  exact run_unbox _ _ (rawBound p q I _ _ _ hw)

theorem alice1 : out2 (impl p q I) KeyExchange.Alg.alice1 kp [] = TDF.keyGen p I := by
  simp only [out2,TDF.keyGen,Impl.run,impl,if_true, if_pos rfl,Machine.run_andThenLin,
    run_first _ _ _ (bounds p q I).2.1 (bounds p q I).1,PMF.pure_bind]
  rfl

theorem alice2 (sk y : List Bool) (hs : sk.length ≤ b) (hy : y.length ≤ b) :
    out1 (impl p q I) KeyExchange.Alg.alice2 kp [sk,y] = TDF.invert p I sk y := by
  simp only [out1,TDF.invert,Impl.run,impl,show KeyExchange.Alg.alice2 ≠ KeyExchange.Alg.alice1 by decide,
    show KeyExchange.Alg.alice2 ≠ KeyExchange.Alg.bob by decide,if_false,Machine.run_andThenLin,
    run_two _ _ _ _ _ (bounds p q I).2.1 (bounds p q I).1 hs hy,PMF.pure_bind]
  rfl

theorem sampLen (pk x : List Bool) (h : x ∈ (TDF.samp p I pk).support) : x.length ≤ b := by
  unfold TDF.samp out1 Impl.run at h
  rw [PMF.map_comp,PMF.mem_support_map_iff] at h
  obtain ⟨w,hw,rfl⟩ := h
  exact (SchnorrID.length_getD_decodeTuple_le _ _ _).trans (rawBound p q I _ _ _ hw)

theorem normS (pk : List Bool) : (norm p q I TDF.Alg.samp).run (encodeTuple [tp,pk]) = TDF.samp p I pk := by
  rw [norm_run]; simp only [TDF.samp,out1,Impl.run,PMF.map_comp]; rfl

theorem normE (pk x : List Bool) : (norm p q I TDF.Alg.eval).run (encodeTuple [tp,pk,x]) = TDF.eval p I pk x := by
  rw [norm_run]; simp only [TDF.eval,out1,Impl.run,PMF.map_comp]; rfl


theorem tailRun (pk x : List Bool) (hk : pk.length ≤ b) (hs : x.length ≤ b) : (tailM p q I).run (encodeTuple [x,pk]) =
      (TDF.eval p I pk x).map (fun y => encodeTuple [y,x]) := by
    dsimp only [tailM]
    rw [Machine.run_andThenLin,run_evaluate _ _ _ _ (bounds p q I).1 hs hk,PMF.pure_bind]
    have ht := (bounds p q I).1
    rw [Tape.Prog.encodeTuple_cons (encodeTuple [tp,pk,x]),Carry.run_onFirst _ (cap b) _ _ (by
      simp [Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,cap]; omega),normE]
    simp only [Tape.Prog.encodeTuple_cons _ [x]]

private theorem forward (P M Q : Machine) (n : ℕ) (input arg rest : List Bool)
    (μ : PMF (List Bool)) (continuation : List Bool → PMF (List Bool))
    (hp : P.run input = PMF.pure (Turing.MultiTapeTM.frame arg ++ rest))
    (hm : M.run arg = μ) (hl : (Turing.MultiTapeTM.frame arg ++ rest).length ≤ n)
    (hq : ∀ x ∈ μ.support, Q.run (Turing.MultiTapeTM.frame x ++ rest) = continuation x) :
    (P.andThenLin ((Carry.onFirst M n).andThenLin Q)).run input = μ.bind continuation := by
  rw [Machine.run_andThenLin,hp,PMF.pure_bind,Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ hl,hm,PMF.bind_map]
  exact Schnorr.bind_congr_on_support _ hq

theorem bobRaw (pk : List Bool) (hk : pk.length ≤ b) : (bob p q I).run (encodeTuple [kp,pk]) =
    (TDF.samp p I pk).bind fun x => (TDF.eval p I pk x).map fun y => encodeTuple [y,x] := by
  have ht := (bounds p q I).1
  have hq := (bounds p q I).2.1
  unfold bob
  apply forward _ _ _ _ _ (encodeTuple [tp,pk]) (encodeTuple [pk]) _ _
  · rw [run_sample _ _ _ _ hq ht hk,Tape.Prog.encodeTuple_cons (encodeTuple [tp,pk])]
  · exact normS p q I pk
  · simp [Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,cap]; omega
  · intro x hx
    rw [← Tape.Prog.encodeTuple_cons x [pk]]
    exact tailRun p q I pk x hk (sampLen p q I pk x hx)

theorem bobLaw (pk : List Bool) (hk : pk.length ≤ b) :
    out2 (impl p q I) KeyExchange.Alg.bob kp [pk] =
      (TDF.samp p I pk).bind fun x => (TDF.eval p I pk x).map fun y => (y,x) := by
  simp only [out2,Impl.run,impl,show KeyExchange.Alg.bob ≠ KeyExchange.Alg.alice1 by decide,if_false,ite_true]
  rw [bobRaw p q I pk hk,PMF.map_bind,PMF.map_bind]
  congr 1
  funext x
  rw [PMF.map_comp,PMF.map_comp]
  congr 1
  funext y
  change ((decodeTuple 2 (encodeTuple [y,x])).getD 0 [],(decodeTuple 2 (encodeTuple [y,x])).getD 1 []) = _
  rw [show 2 = [y,x].length from rfl,decodeTuple_encodeTuple]
  rfl

end Foundations.TDFExchange
