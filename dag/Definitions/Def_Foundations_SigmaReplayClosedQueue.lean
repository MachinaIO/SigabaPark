import Definitions.Def_Foundations_SigmaReplayClosedSplice
import Definitions.Def_Foundations_SigmaSessionQueue
import Definitions.Def_Foundations_SigmaReplayCost

/-! The global bounded replay queue uses the native challenge splicer on
each trial. A fixed-width backend suffices even on malformed jobs. -/
namespace Foundations.SigmaReplayClosedQueue
open SigabaNeo Cslib SigmaReplayClosedSplice MerkleBounds

structure Params where
  base : SigmaReplayClosedSplice.Input
  slots : ℕ
  width : ℕ
  clock : ℕ

def size (p : Params) := SigmaReplayClosedSplice.size p.base+p.slots+p.width+p.clock
noncomputable def backend (p : Params) := trial p.base.h p.base.j p.base.n p.base.R
noncomputable def machine (p : Params) :=
  SigmaReplayLoop.machine p.slots p.base.j p.width p.clock (backend p)

theorem uniform : ∃ C d : ℕ,∀ p : Params,(machine p).cost ≤ C*(size p+1)^d := by
  obtain ⟨V,e,hv⟩ := SigmaReplayClosedSplice.uniform
  obtain ⟨K,f,hk⟩ := SigmaReplayCost.uniform
  have b : Poly size (fun p => SigmaReplayClosedSplice.size p.base) := MerkleBounds.linear (fun p => by unfold size;omega)
  have n : Poly size (fun p => p.slots+p.base.j+p.width+p.clock) := MerkleBounds.linear (fun p => by unfold size SigmaReplayClosedSplice.size;omega)
  have w : Poly size (fun p => (backend p).cost) :=
    (((MerkleBounds.const V).mul ((b.add (MerkleBounds.const 1)).pow e))).of_le (fun p => hv p.base)
  exact (((MerkleBounds.const K).mul (((n.add w).add (MerkleBounds.const 1)).pow f))).of_le
    (fun p => hk ⟨p.slots,p.base.j,p.width,p.clock,backend p⟩)

def read (w : List Bool) := (w.headD false,w.tail)
noncomputable def kernel (p : Params) (w : List Bool) := ((backend p).run w).map read

theorem aligned (p : Params) (width : ∀ x z,z∈(p.base.R.run x).support → z.length=p.width+1)
    (w z : List Bool) (hz : z∈((backend p).run w).support) : z.length=p.width+1 := by
  simp only [backend,trial,Machine.run_andThenLin,PMF.mem_support_bind_iff] at hz
  rcases hz with ⟨_,_,_,_,v,_,h⟩
  exact width v z h

theorem kernel_run (p : Params) (width : ∀ x z,z∈(p.base.R.run x).support → z.length=p.width+1) (w : List Bool) :
    (backend p).run w=(kernel p w).map (fun o => o.1::o.2) := by
  rw [kernel,PMF.map_comp]
  symm
  conv_rhs => rw [←PMF.map_id ((backend p).run w)]
  apply Probability.PMF.map_congr_on_support
  intro z hz
  have len := aligned p width w z hz
  cases z <;> simp_all [read]

theorem kernel_width (p : Params) (width : ∀ x z,z∈(p.base.R.run x).support → z.length=p.width+1)
    (w : List Bool) (t : Bool × List Bool) (ht : t∈(kernel p w).support) : t.2.length=p.width := by
  rw [kernel,PMF.mem_support_map_iff] at ht
  obtain ⟨z,hz,rfl⟩ := ht
  have len := aligned p width w z hz
  cases z <;> simp_all [read]

theorem execution (p : Params) (hp : 0<p.slots)
    (width : ∀ x z,z∈(p.base.R.run x).support → z.length=p.width+1)
    (s : SigmaReplayQueue.State) (fit : SigmaReplayQueue.Fits p.slots p.base.j p.width s) :
    (machine p).run (SigmaReplayLoop.framed s)=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step p.base.j p.width (kernel p)) p.clock s).map SigmaReplayQueue.pack := by
  exact SigmaReplayLoop.law _ _ _ _ _ hp _ (kernel_run p width) (kernel_width p width) s fit

open SigmaSessionCoupling SigmaReplayCutoff SigmaReplayPaid SigmaReplayQueue SigmaReplayLoop SigmaSessionQueue
open scoped ENNReal

theorem timeout {S : Type} (p : Params) (N : ℕ) (hp : 0<p.slots) (hn : 0<N) (hk : p.clock≤N)
    (width : ∀ x z,z∈(p.base.R.run x).support → z.length=p.width+1)
    (D : PMF S) (selected : S → Fin p.slots → Option (List Bool))
    (wide : ∀ s∈D.support,∀ w∈slots (selected s),w.length=p.base.j)
    (proposal : Fin p.slots → PMF (List Bool)) (rate : List Bool → ℝ)
    (nonneg : ∀ w,0≤rate w)
    (mass : ∀ i w,(D.map (fun s => selected s i)) (some w)≤proposal i w*ENNReal.ofReal (rate w))
    (hit : ∀ w,rate w-1/(N:ℝ)≤((kernel p w).map Prod.fst true).toReal) :
    p.clock*mean (D.bind (fun s => (SigmaReplayClosedQueue.machine p).run (framed (load p.slots p.base.j p.width (slots (selected s))))))
      (fun w => busy (decode (encodeTuple [w]))) ≤ 2*p.slots :=
  sharp _ _ _ _ _ hp hn hk _ _ (kernel_run p width) (kernel_width p width) D selected wide proposal rate nonneg mass hit

end Foundations.SigmaReplayClosedQueue
