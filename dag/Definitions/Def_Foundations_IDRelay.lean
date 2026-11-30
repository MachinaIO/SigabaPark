import Definitions.Def_Foundations_IDRelayGame
import Definitions.Def_Foundations_IDRelayCost
import Definitions.Def_Foundations_ThresholdOracleClock
import Definitions.Def_Foundations_GQCost

/-! # Direct identification with a finite-bit public transcript simulator
Boneh–Shoup, Theorem 19.3, p. 761. The same compiled direct adversary is
used for every verification key. Its clocked input adapter accepts variable
key lengths. The only simulation hypothesis concerns the supplied machine's
transcript distribution on keys in the support of honest key generation. -/
namespace Foundations.IDRelay
open SigabaNeo SigabaNeo.Tape.Prog Cslib IDRelayTape IDRelayGame
open scoped ENNReal

noncomputable def cap (p : ID.Params) (I : Impl ID.sig) :=
  2*(ID.paramsWord p).length+2*(I.machine ID.Alg.gen).time+2
noncomputable def adversary (p : ID.Params) (I : Impl ID.sig) (M : Machine) (A : Machine 4) :=
  wrapper M (cap p I) (replyLimit I M) (ThresholdOracleClock.machine A)

theorem key_width (p : ID.Params) (I : Impl ID.sig) (k : W × W) (h : k∈(ID.gen p I).support) :
    (input p k.1).length≤cap p I := by
  rw [ID.gen,out2,Impl.run,PMF.map_comp,PMF.mem_support_map_iff] at h
  obtain ⟨v,hv,rfl⟩ := h
  have hr := ElGamalM.length_le_time_of_mem (I.machine ID.Alg.gen) _ v hv
  have h := SchnorrID.length_getD_decodeTuple_le (ID.sig ID.Alg.gen).outputs.length 0 v
  rw [List.getD_eq_getElem?_getD] at h
  simp [input,cap,encodeTuple_cons,encodeTuple_nil,Function.comp_def];omega

theorem run_halting {τ : Type} (M : Machine) (N L : ℕ) (A : Machine 4) (O : Host τ)
    (x : W) (u : τ) (hx : x.length≤N) (hm : M.time≤L)
    (halted : ∀ (H : Fin 4 × W → StateT (S × τ) PMF W) s, OutQ.Halts A H x s) :
    (wrapper M N L A).runWith O x u =
      (A.runWith (fun q => joint M N L O (q.1.castSucc,q.2)) x ((false,x),u)).map fun r => (r.1,r.2.2) := by
  let A' := InSubmit.submit A N
  let T := A'.time
  have h := InlineFwd.runWith_fwdMachine (routines M T N L) A' [false] (timeCap M T N L) L O enc
    (fun s => s.2.length≤N+1) (joint M N L O) (fun o => Finset.single_le_sum (f:=fun j => (routines M T N L j).time)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)) (runs M T N L O)
    (fun o b s u _ hs => invariant M N L O o b s u hs hm) (false,[]) (by simp) rfl x u
  let J := joint M N L O
  change (InlineFwd.fwdMachine _ A' [false] _ L).runWith O x u = _
  rw [h]
  change ((InSubmit.submit A N).runWith J x ((false,[]),u)).map _ = _
  rw [InSubmit.runWith_submit_le A N J x hx _ (fun r _ => halted _ _)]
  change ((PMF.pure ([],((false,x.take (N+1)),u))).bind _).map _ = _
  rw [PMF.pure_bind,List.take_of_length_le (by omega : x.length≤N+1)]

theorem experiment (p : ID.Params) (I : Impl ID.sig) (M : Machine) (A : Machine 4) :
    ID.exp p I ID.Attack.direct (adversary p I M A) = IDTranscript.simulated p I (fun vk => M.run (input p vk)) A := by
  unfold ID.exp IDTranscript.simulated
  rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  let x := input p k.1
  change (adversary p I M A).runWith (SchnorrID.odir p I k.1 k.2) x {} =
    A.runWith (IDTranscript.relay _ k.1 (SchnorrID.odir p I k.1 [])) x {}
  have host_eq : SchnorrID.odir p I k.1 k.2=SchnorrID.odir p I k.1 [] := by
    funext q;rcases q with ⟨o,w⟩;fin_cases o <;> rfl
  rw [←host_eq]
  let J := fun q : Fin 4 × W => joint M (cap p I) (replyLimit I M) (SchnorrID.odir p I k.1 k.2) (q.1.castSucc,q.2)
  let proj := fun r : W × S × ID.GameState => (r.1,r.2.2)
  calc
    _ = ((ThresholdOracleClock.machine A).runWith J x ((false,x),{})).map proj :=
      run_halting M (cap p I) (replyLimit I M) _ _ _ _ (key_width p I k hk) (by unfold replyLimit;omega)
        (fun H s => ThresholdOracleClock.halts A H x s)
    _ = (A.runWith J x ((false,x),{})).map proj :=
      congrArg (PMF.map proj) (ThresholdOracleClock.law A J x ((false,x),{}))
    _ = _ := projected p I M (cap p I) A k.1 k.2

noncomputable def size (p : ID.Params) (I : Impl ID.sig) (M : Machine) (A : Machine 4) :=
  p.secBits+(I.machine ID.Alg.gen).cost+(I.machine ID.Alg.verify1).cost+M.cost+A.cost

theorem uniform : ∃ K d : ℕ, ∀ (p : ID.Params) (I : Impl ID.sig) (M : Machine) (A : Machine 4),
    (adversary p I M A).cost ≤ K*(size p I M A+1)^d := by
  obtain ⟨C,d,h⟩ := IDRelayCost.uniform
  refine ⟨C*80^d,3*d,?_⟩
  intro p I M A
  let X := size p I M A+1
  have hx : 1≤X := by unfold X;omega
  have hx3 : X≤X^3 := by nlinarith [Nat.one_le_pow 2 X hx]
  have ha : A.cost≤X := by unfold X size;omega
  have ht : A.time≤A.cost := Nat.le_add_right ..
  have hm : M.time≤M.cost := Nat.le_add_right ..
  have hg : (I.machine ID.Alg.gen).time≤(I.machine ID.Alg.gen).cost := Nat.le_add_right ..
  have hv : (I.machine ID.Alg.verify1).time≤(I.machine ID.Alg.verify1).cost := Nat.le_add_right ..
  have ca : (ThresholdOracleClock.machine A).cost≤18*X^3 := by
    apply (ThresholdOracleClock.cost A).trans
    calc
      _ ≤ 2*(3*X)^2*X := by gcongr <;> omega
      _ = _ := by ring
  have pn : (ID.paramsWord p).length=2*p.secBits+1 := by simp [ID.paramsWord,encodeTuple_cons,encodeTuple_nil,unary]
  have capb : cap p I≤8*X := by unfold cap;rw [pn];unfold X size;omega
  have lim : replyLimit I M≤7*X := by unfold replyLimit X size;omega
  have m : M.cost≤X := by unfold X size;omega
  apply (h M (cap p I) (replyLimit I M) (ThresholdOracleClock.machine A)).trans
  calc
    _ ≤ C*(80*X^3)^d := by gcongr;omega
    _ = _ := by rw [mul_pow,←pow_mul];ring

theorem security (p : ID.Params) (I : Impl ID.sig) (M : Machine) (A : Machine 4) (δ : ℝ≥0∞)
    (hs : ∀ k∈(ID.gen p I).support, IDTranscriptError.Close (IDTranscript.transcript p I k.1 k.2)
      (M.run (input p k.1)) δ) (event : Set (W × ID.GameState)) :
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event ≤
    (ID.exp p I ID.Attack.direct (adversary p I M A)).toOuterMeasure event + A.time*δ := by
  rw [experiment]
  exact IDTranscriptError.experiment p I A _ δ hs event
end Foundations.IDRelay
