import Definitions.Def_Foundations_SaltedForwardMachine

/-! # Whole-run simulation by the salted signing relay

Each allowed message triggers one randomized digest computation and one
host signing query. For the signature host the reply clock can be taken
directly from the base signer's time. The private salt is appended locally. -/
namespace Foundations.SaltedSigningRelay
open SigabaNeo Cslib
open SaltedSignatureTape (W payload)
open SaltedForwardMachine (machine handler width joint)

noncomputable def draws (mode : Bool) (k : ℕ) (H : Machine) (m : W) : PMF (W × W) :=
  (uniformWord k).bind fun r => (H.run (encodeTuple [m,r])).map fun h => (payload mode r h,r)

theorem simulate {τ : Type} (O : Fin 1 × W → StateT τ PMF W) (M : Machine) (draw : W → PMF (W × W))
    (lens : List ℕ) (A : Machine 1) (lim : ℕ)
    (law : ∀ q, q.length≤A.time → M.run q = (draw q).map fun z => encodeTuple [z.1,z.2])
    (input : W) (s : τ) :
    (machine M lens A lim).runWith O input s =
      (A.runWith (joint O draw lens lim) input ((),s)).map (fun r => (r.1,r.2.2)) := by
  apply InlineFwd.runWith_fwdMachine _ _ _ _ _ O (fun _ : Unit => []) (fun _ => True)
    (joint O draw lens lim) (fun _ => le_rfl) _ _ () trivial rfl
  · intro o q st hq _
    fin_cases o
    exact SaltedForwardMachine.runs O M draw lens A.time lim law q hq
  · intro o q st t hq _ z hz
    refine ⟨trivial,?_⟩
    by_cases valid : q.length∈lens
    · simp only [joint,valid,ite_true,PMF.mem_support_bind_iff] at hz
      obtain ⟨⟨x,r⟩,hd,hm⟩ := hz
      obtain ⟨⟨a,u⟩,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
      have hf : encodeTuple [x,r] ∈ (M.run q).support := by
        rw [law q hq];exact (PMF.mem_support_map_iff ..).mpr ⟨_,hd,rfl⟩
      have hr := (SaltedForwardMachine.fieldBounds M q x r hf).2
      have ha := List.length_take_le lim a
      simp only [PRFMAC.length_two]; unfold width;omega
    · simp [joint,valid] at hz
      simp [hz]

noncomputable def relay (mode : Bool) (b k : ℕ) (H : Machine) (lens : List ℕ) (A : Machine 1) (lim : ℕ) :=
  machine (SaltedForgeryTape.request mode b k H) lens A lim

theorem law {τ : Type} (O : Fin 1 × W → StateT τ PMF W) (mode : Bool) (b k : ℕ)
    (H : Machine) (lens : List ℕ) (A : Machine 1) (lim : ℕ) (hb : A.time≤b) (hk : k≤b)
    (ht : H.time≤b) (input : W) (s : τ) :
    (relay mode b k H lens A lim).runWith O input s =
      (A.runWith (joint O (draws mode k H) lens lim) input ((),s)).map (fun r => (r.1,r.2.2)) := by
  apply simulate
  intro q hq
  simpa [draws,PMF.map_bind,PMF.map_comp,Function.comp_def] using
    SaltedForgeryTape.requestLaw mode b k H q (hq.trans hb) hk ht

theorem signLength (p : Signature.Params) (s : Impl Signature.sig) (lim : Option ℕ) (sk : W)
    (q : Fin 1 × W) (l : List (W × W)) (r : W × List (W × W))
    (h : r∈(Signature.signOracle p s lim sk q l).support) :
    r.1.length ≤ (s.machine Signature.Alg.sign).time := by
  unfold Signature.signOracle at h
  split at h
  · obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    rw [Signature.sign,Glue.out1_eq_map s Signature.Alg.sign (by decide)] at ha
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    exact (EtM.length_decode_le z).trans (MLoop.length_le_time_of_mem_run _ _ _ hz)
  · simp at h; simp [h]

noncomputable def oracle (p : Signature.Params) (s : Impl Signature.sig) (sk : W) (mode : Bool)
    (k : ℕ) (H : Machine) (lens : List ℕ) (q : Fin 1 × W) (log : List (W × W)) :=
  if q.2.length∈lens then (draws mode k H q.2).bind fun z =>
    (Signature.signOracle p s none sk (0,z.1) log).map fun a => (encodeTuple [a.1,z.2],a.2)
  else PMF.pure ([],log)

theorem hostLaw (p : Signature.Params) (s : Impl Signature.sig) (sk : W) (mode : Bool)
    (b k : ℕ) (H : Machine) (lens : List ℕ) (A : Machine 1) (hb : A.time≤b) (hk : k≤b) (ht : H.time≤b)
    (input : W) (log : List (W × W)) :
    (relay mode b k H lens A (s.machine Signature.Alg.sign).time).runWith (Signature.signOracle p s none sk) input log =
    A.runWith (oracle p s sk mode k H lens) input log := by
  rw [law _ _ _ _ _ _ _ _ hb hk ht]
  apply ProbOracleComp.runWith_map_state _ _ Prod.snd
  intro q st
  obtain ⟨u,l⟩ := st
  by_cases valid : q.2.length∈lens
  · simp only [oracle,joint,valid,ite_true,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro z _
    rw [PMF.map_comp]
    apply Probability.PMF.map_congr_on_support
    intro a ha
    simp [Function.comp_def,Prod.map_def,List.take_of_length_le (signLength p s none sk _ _ _ ha)]
  · simp [oracle,joint,valid]

end Foundations.SaltedSigningRelay
