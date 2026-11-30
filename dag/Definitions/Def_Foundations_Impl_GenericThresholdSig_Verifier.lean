import Definitions.Def_Foundations_Impl_GenericThresholdSig_VerifyLoader

/-! # Verify the submitted threshold signature with the compiled combiner -/
namespace Foundations.GenericThresholdSig.VerifyTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GGMHM GlueP

def decision (v : Bool) := encodeTuple [[v]]
def endP (T : ℕ) : Prog 42 := rdN 1 0 39 (T+1) ⨾ .prim (.tail 1) ⨾
  .ifBit 0 (.ifBit 1 (putW 41 (decision true)) (putW 41 (decision false))) (putW 41 (decision false))

noncomputable def endM (T : ℕ) := boundedM (endP T) (2*T+2)

theorem end_shape (T : ℕ) : (endP T).LoopFree ∧ (endP T).CoinFree := by
  have a := cf_rdN (1:Fin 42) 0 39 (T+1)
  have b := coinFree_putW (41:Fin 42) (decision true)
  have c := coinFree_putW (41:Fin 42) (decision false)
  constructor
  · exact ⟨lf_rdN ..,trivial,⟨loopFree_putW ..,loopFree_putW ..⟩,loopFree_putW ..⟩
  · simp only [Prog.CoinFree] at *
    simp [endP,Prog.coinFreeB, *]

theorem run_end (T : ℕ) (w flag : Word) (h : w.length ≤ T) (hf : flag.length ≤ 1) :
    (endM T).run (frame w ++ flag) = PMF.pure (decision (hd flag && hd w.tail)) := by
  rw [endM,run_boundedM _ (end_shape ..).1 (end_shape ..).2,List.take_of_length_le (by simp; omega),
    endP,run_seq,run_rdN (by decide) (by decide) (by decide) w flag _ _ (by simp [inputStore])
      (by simp [inputStore]) (by omega),run_seq,run_prim]
  cases he : hd flag <;> cases hw : hd w.tail <;>
    simp [run_ifBit,run_putW,Prim.apply,inputStore,he,hw]

def maxInput (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :=
  3*CombineTape.cap p b S + 15
def maxPacket (N t b : ℕ) := 100*(H N t b+1)

noncomputable def verifier (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :=
  let N := maxInput p b S
  let k := Signature.cost S
  let C := CombineTape.machine p b S
  (routeM N p.n p.t k).andThenLin
    ((Carry.onFirst C (maxPacket N p.t k)).andThenLin (endM C.time))

theorem reject (C : Machine) (L : ℕ) (hl : 1 ≤ L) :
    ((Carry.onFirst C L).andThenLin (endM C.time)).run noPacket = PMF.pure (decision false) := by
  change ((Carry.onFirst C L).andThenLin (endM C.time)).run (frame [] ++ []) = _
  rw [Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ (by simpa using hl),PMF.bind_map]
  trans (C.run []).bind (fun _ => PMF.pure (decision false))
  swap
  · exact PMF.bind_const ..
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw
  simpa [hd] using run_end C.time w [] (MLoop.length_le_time_of_mem_run C [] w hw) (by decide)

theorem valid_sig (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (pk m : Word)
    (J : Finset ℕ) (ws : List Word) (hj : Threshold.IsIndexSet p.n p.t J) (hl : ws.length = p.t)
    (hw : ∀ w ∈ ws, w.length ≤ Signature.cost S) :
    valid b S p.n p.t (Signature.cost S) pk m (signature J ws) ↔ bad b S p.n pk m J ws = ∅ := by
  constructor
  · rintro ⟨K,ss,_,_,_,he,h⟩
    have e := encodeTuple_injective he
    change [encFinset J,encodeTuple ws] = [encFinset K,encodeTuple ss] at e
    simp only [List.cons.injEq,eq_self,and_true] at e
    have hjk : J=K := by
      have el := encodeTuple_injective e.1
      have hh := congrArg (List.map List.length) el
      simp [unary,List.map_map,Function.comp_def] at hh
      have hset := congrArg List.toFinset hh
      simpa using hset
    simpa [hjk,encodeTuple_injective e.2] using h
  · exact fun h => ⟨J,ws,hj,hl,hw,rfl,h⟩

open Classical in
theorem run_verifier (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (ks : List Key)
    (m w : Word) (hk : ks.length = p.n) (hall : ∀ k ∈ ks, k ∈ (Signature.keyGen b S).support)
    (hm : ThresholdSig.IsMsg p m) :
    (verifier p b S).run (encodeTuple [ThresholdSig.paramsWord p,(pack ks).1,m,w]) =
      PMF.pure (decision (decide (valid b S p.n p.t (Signature.cost S) (pack ks).1 m w))) := by
  let k := Signature.cost S
  let N := maxInput p b S
  let L := maxPacket N p.t k
  let C := CombineTape.machine p b S
  let a := ThresholdSig.paramsWord p
  let pk := (pack ks).1
  have hL : 1 ≤ L := by dsimp [L,maxPacket]; omega
  change (((routeM N p.n p.t k).andThenLin ((Carry.onFirst C L).andThenLin (endM C.time))).run
    (encodeTuple [a,pk,m,w])) = _
  rw [Machine.run_andThenLin,route_run,PMF.pure_bind]
  by_cases hv : syntaxOK p.n p.t k w
  · obtain ⟨J,ws,hj,hl,hw,rfl⟩ := (syntax_iff ..).mp hv
    let x := encodeTuple [a,pk,m,encFinset J,encodeTuple ws]
    have hx := CombineTape.input_len p b S ks m J ws hk hall hm hj hl hw
    change x.length ≤ CombineTape.cap p b S at hx
    have hx' := hx
    dsimp [x] at hx'
    simp [GGM.length_encodeTuple'] at hx'
    have hv' : (encodeTuple [a,pk,m,signature J ws]).length ≤ N := by
      dsimp [N,maxInput,signature]; simp [GGM.length_encodeTuple']; omega
    rw [if_pos hv',packet_good _ _ _ _ _ _ _ _ hj hl hw]
    have hc := CombineTape.machine_run p b S ks m J ws hk hall hm hj hl hw
    let F := bad b S p.n pk m J ws
    let out := if F = ∅ then true::signature J ws else false::encFinset F
    change C.run x = PMF.pure (encodeTuple [out]) at hc
    have ht := MLoop.length_le_time_of_mem_run C x (encodeTuple [out]) (by simp [hc])
    change ((Carry.onFirst C L).andThenLin (endM C.time)).run (frame x ++ [true]) = _
    rw [Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ (by
      simp [L,maxPacket,H,N,maxInput]; omega),hc,PMF.pure_map,PMF.pure_bind,run_end _ _ _ ht (by decide)]
    rw [propext (valid_sig p b S pk m J ws hj hl hw)]
    change PMF.pure (decision (hd [true] && hd (encodeTuple [out]).tail)) = PMF.pure (decision (@decide (F=∅) (Classical.propDecidable _)))
    by_cases he : F=∅ <;> simp [out,he,hd,encodeTuple_single]
  · have hn : ¬valid b S p.n p.t k pk m w := by
      rintro ⟨J,ws,hj,hl,hw,he,_⟩; exact hv ((syntax_iff ..).mpr ⟨J,ws,hj,hl,hw,he⟩)
    change _ = PMF.pure (decision (decide (valid b S p.n p.t k pk m w)))
    simp only [packet,if_neg hv,ite_self,decide_eq_false hn]
    exact reject C L hL

end Foundations.GenericThresholdSig.VerifyTape
