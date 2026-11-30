import Definitions.Def_Foundations_OTProtocolSessions
import Definitions.Def_Foundations_RevocationTreeReceiver
import Definitions.Def_Foundations_Impl_GGM_HMain
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! Repeated, randomized state transitions for adaptive OPRF sessions. A single
copy of the transition machine handles every round, including fresh coin draws. -/
namespace Foundations.OTSessionLoop
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM
open AdaptiveOTSessions RevocationTree.Device
abbrev Word := List Bool

noncomputable def unframe (B : ℕ) := pM (rdN 41 0 39 (B+1)) (2*B+1)

theorem unframe_run (B : ℕ) (x : Word) (hx : x.length≤B) :
    (unframe B).run (MultiTapeTM.frame x)=PMF.pure x := by
  rw [unframe,run_pM _ (lf_rdN ..) (cf_rdN ..) _ _ (by simp [length_frame];omega),
    run_rdN (o:=41) (x:=0) (d:=39) (by decide) (by decide) (by decide) x [] _ _
      (by simp [inputStore]) (by simp [inputStore]) (by omega)]
  simp [inputStore]

theorem unframe_cost (B : ℕ) : (unframe B).cost ≤ KM*(12*(B+1))^2 := by
  apply (cost_pM_le _ (lf_rdN ..) _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [pcount_rdN];omega

noncomputable def repeats (M : Machine) (B t : ℕ) :=
  (frameM B).andThenLin (MLoop.loopMachine M (idM (2*B+1)) (unframe B) (2*B+1) t)

theorem run_repeats (M : Machine) (B t : ℕ) (cap : ∀ a : Word, a.length≤B → ∀ w∈(M.run a).support,w.length≤B) (x : Word) (hx : x.length≤B) :
    (repeats M B t).run x = sessions M.run t x := by
  let wrap := MultiTapeTM.frame
  let step := fun z => (M.run (StreamCipher.dec1 z)).map wrap
  let Inv := fun (_ : ℕ) z => ∃ u : Word,u.length≤B ∧ z=wrap u
  have st (a : Word) : step (wrap a)=(M.run a).map wrap := by simp [step,wrap,dec1_frame]
  have hr (j : ℕ) (z) (hz : Inv (j+1) z) : ∃ a rest,z=MultiTapeTM.frame a++rest ∧
      ((M.run a).bind fun w => (idM (2*B+1)).run (MultiTapeTM.frame w++rest))=step z := by
    obtain ⟨a,ha,rfl⟩ := hz
    refine ⟨a,[],by simp [wrap],?_⟩
    rw [st,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    simp only [List.append_nil]
    exact run_idM _ _ (by simp [length_frame];have := cap a ha w hw;omega)
  have hi (j : ℕ) (z) (hz : Inv (j+1) z) (w) (hw : w∈(step z).support) : Inv j w := by
    obtain ⟨a,ha,rfl⟩ := hz
    rw [st] at hw
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    exact ⟨y,cap a ha y hy,rfl⟩
  have iter (k : ℕ) (a : Word) (ha : a.length≤B) :
      (Iterate.kpow step k (wrap a)).bind (unframe B).run = sessions M.run k a := by
    induction k generalizing a with
      | zero => exact (PMF.pure_bind ..).trans (unframe_run B a ha)
      | succ k ih =>
        simp only [Iterate.kpow,sessions,st,PMF.bind_bind,PMF.bind_map,Function.comp_def]
        apply Probability.PMF.bind_congr_on_support
        intro w hw;exact ih w (cap a ha w hw)
  rw [repeats,Machine.run_andThenLin,frame_run B x hx,encodeTuple_single,PMF.pure_bind,
    MLoop.run_loopMachine step Inv hr hi (2*B+1) t _ (show Inv t (wrap x) from ⟨x,hx,rfl⟩)
      (by simp [wrap,length_frame];omega)]
  exact iter t x hx

open MerkleBounds

theorem repeat_poly {ι : Type} {z B t : ι → ℕ} {M : ι → Machine}
    (hb : Poly z B) (ht : Poly z t) (hm : Poly z fun i => (M i).cost) :
    Poly z (fun i => (repeats (M i) (B i) (t i)).cost) := by
  have hn := ((const 2).mul hb).add (const 1)
  have hR := ((const KM).mul ((hn.add (const 2)).pow 2)).of_le fun i => cost_idM_le (2*B i+1)
  have hQ := ((const KM).mul (((const 12).mul (hb.add (const 1))).pow 2)).of_le fun i => unframe_cost (B i)
  have hF := ((const KM).mul ((((const 6).mul hb).add (const 4)).pow 2)).of_le fun i => frame_cost (B i)
  have hl := (((const KL).mul (((((hn.add ht).add hR).add hQ).add (const 1)).pow 8)).mul (hm.pow 6)).of_le
    (fun i => (MLoop.cost_loopMachine_le_pow (M i) (idM (2*B i+1)) (unframe (B i)) (2*B i+1) (t i)).trans
      (Nat.mul_le_mul_right _ (loopC_le ..)))
  exact (((const 500000).mul hF).mul hl).of_le fun i => Machine.cost_andThenLin_le_mul .. 

end Foundations.OTSessionLoop
