import Definitions.Def_Foundations_Impl_GenericThresholdSig_VerifyRoute

/-! # Bounded verification loader on signature candidates of arbitrary length -/
namespace Foundations.GenericThresholdSig.VerifyTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM

theorem shape_win (h : ℕ) : (win h).LoopFree ∧ (win h).CoinFree :=
  ⟨⟨lf_frmL ..,lf_frmN ..,trivial⟩,SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (SchnorrM.SchnorrImpl.cf_seq (cf_frmN ..) rfl)⟩

theorem shape_gate (h t : ℕ) : (gate h t).LoopFree ∧ (gate h t).CoinFree := by
  have a := cf_frmL 10 h [8,9]
  have b := coinFree_putW (11:Fin 42) (unary t)
  have c := (shape_win h).2
  have d := coinFree_putW (41:Fin 42) noPacket
  constructor
  · exact ⟨trivial,trivial,lf_frmL ..,loopFree_putW ..,trivial,trivial,⟨⟨(shape_win ..).1,loopFree_putW ..⟩,loopFree_putW ..⟩,loopFree_putW ..⟩
  · simp only [Prog.CoinFree] at *
    simp [gate,lose,Prog.coinFreeB, *]

theorem shape_good (N n t b : ℕ) : (good N n t b).LoopFree ∧ (good N n t b).CoinFree := by
  have h := cf_rdL (0:Fin 42) 39 (N+1) inputs
  have f := cf_rdN (6:Fin 42) 5 39 (N+1)
  have g := cf_rdN (7:Fin 42) 5 39 (N+1)
  have i := (IndexScan.shape_code (IndexScan.indices n)).2
  have s := (ShareTape.shape N b t).2
  have e := (shape_gate (H N t b) t).2
  constructor
  · exact ⟨lf_rdL ..,trivial,lf_rdN ..,lf_rdN ..,trivial,(IndexScan.shape_code ..).1,trivial,(ShareTape.shape ..).1,(shape_gate ..).1⟩
  · simp only [Prog.CoinFree] at *
    simp [good,Prog.coinFreeB, *]

theorem shape (N n t b : ℕ) : (routeP N n t b).LoopFree ∧ (routeP N n t b).CoinFree := by
  obtain ⟨g,c⟩ := shape_good N n t b
  have h := cf_dropL (19:Fin 42) N
  have l := coinFree_putW (41:Fin 42) noPacket
  constructor
  · exact ⟨trivial,lf_dropL ..,g,loopFree_putW ..⟩
  · simp only [Prog.CoinFree] at *
    simp [routeP,lose,Prog.coinFreeB, *]

theorem route_run (N n t b : ℕ) (a pk m w : Word) :
    (routeM N n t b).run (encodeTuple [a,pk,m,w]) =
      PMF.pure (if (encodeTuple [a,pk,m,w]).length ≤ N then packet n t b a pk m w else noPacket) := by
  let x := encodeTuple [a,pk,m,w]
  change (routeM N n t b).run x = PMF.pure (if x.length ≤ N then _ else _)
  rw [routeM,run_boundedM _ (shape ..).1 (shape ..).2,routeP,run_seq,run_prim,run_seq,run_dropL,run_ifBlank]
  by_cases hx : x.length ≤ N
  · rw [if_pos hx,List.take_of_length_le (by omega)]
    have he : Function.update (Function.update (inputStore (0:Fin 42) x) 19 ((inputStore (0:Fin 42) x) 0)) 19
        ((((Function.update (inputStore (0:Fin 42) x) 19 ((inputStore (0:Fin 42) x) 0)) 19)).drop N) = inputStore 0 x := by
      funext i; by_cases i=19 <;> simp_all [Function.update_apply,inputStore,List.drop_eq_nil_iff.mpr hx]
    simp only [Prim.apply,he]
    rw [if_pos (by simp [inputStore])]
    exact congrArg PMF.pure (good_run _ _ _ _ _ _ _ _ hx)
  · rw [if_neg hx,if_neg (by simp [Prim.apply,inputStore,List.drop_eq_nil_iff]; omega)]
    simp [lose,run_putW]

theorem count_route (N n t b : ℕ) :
    pcount (routeP N n t b) ≤ 1000*(n+1)^2 + 1000*(t+1)*(N+b+1) + 1000*(H N t b +1) := by
  have hi := IndexScan.count_code n (IndexScan.indices n) (by
    intro i hi; change i ∈ (Finset.Icc 1 n).sort (· ≤ ·) at hi
    exact (Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 n by simpa using hi)).2)
  have hn : (IndexScan.indices n).length = n := by simp [IndexScan.indices]
  rw [hn] at hi
  have hs := ShareTape.count_code N b t
  simp only [routeP,good,gate,win,lose,pcount,pcount_rdN,pcount_rdL,pcount_frmL,pcount_frmN,pcount_putW,pcount_dropL,
    inputs,List.length_cons,List.length_nil,noPacket,MultiTapeTM.frame_nil,unary,List.length_replicate]
  nlinarith

end Foundations.GenericThresholdSig.VerifyTape
