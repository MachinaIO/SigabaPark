import Definitions.Def_Foundations_SigmaSessionInitTape

/-! Uniform clock and description size of stable compaction, including
installation before the shared replay loop. -/
set_option maxHeartbeats 1500000
namespace Foundations.SigmaSessionInitCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM SigmaSessionInitTape
open SigmaShares SigmaReplayClosedQueue MerkleBounds GQCost RSAHashWires RSAHashStages ShamirRoot

theorem uniform : ∃ C d : ℕ,∀ B j a,(SigmaSessionInitTape.machine B j a).cost≤C*(B+j+a+1)^d := by
  let size := fun x : ℕ × ℕ × ℕ => x.1+x.2.1+x.2.2
  have b : Poly size (fun x => x.1) := linear (by intro x; dsimp [size];omega)
  have j : Poly size (fun x => x.2.1) := linear (by intro x; dsimp [size];omega)
  have a : Poly size (fun x => x.2.2) := linear (by intro x; dsimp [size];omega)
  have h : Poly size (fun x => (SigmaSessionInitTape.machine x.1 x.2.1 x.2.2).cost) := by
    apply Poly.of_le _ (fun x : ℕ × ℕ × ℕ => cost_parseM_le [1,2] (shape x.1 x.2.1 x.2.2).1 _ _)
    simp only [core,scan,step,finish,zeros,SigmaSessionInitTape.bound,pcount_rep,pcount_mvL,pcount_dropL,pcount_frmL,pcount,
      List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  obtain ⟨C,d,h⟩ := h
  exact ⟨C,d,fun B j a => h (B,j,a)⟩

def n (p : Params) := SigmaReplayLoop.length p.slots p.base.j p.width
noncomputable def pipeline (p : Params) :=
  (SigmaSessionInitTape.machine p.slots p.base.j p.width).andThenLin
    ((routeN (n p) [] (.framed .input)).M.andThenLin (SigmaReplayClosedQueue.machine p))

theorem execution (p : Params) (hp : 0<p.slots) (rows : List Row) (hb : rows.length=p.slots)
    (hw : ∀ r∈rows,r.2.length=p.base.j)
    (width : ∀ x z,z∈(p.base.R.run x).support → z.length=p.width+1) :
    (pipeline p).run (inp rows)=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step p.base.j p.width (kernel p)) p.clock
        (SigmaSessionQueue.load p.slots p.base.j p.width (selected rows))).map SigmaReplayQueue.pack := by
  let s := SigmaSessionQueue.load p.slots p.base.j p.width (selected rows)
  have fit := (SigmaSessionQueue.packed p.slots p.base.j p.width (selected rows)
    (hb ▸ (List.length_filterMap_le .. : (selected rows).length≤rows.length))
    (by intro w h
        obtain ⟨⟨b,v⟩,hr,e⟩ := List.mem_filterMap.mp h
        cases b <;> simp at e
        subst w
        exact hw _ hr)).1
  have len : (SigmaReplayQueue.pack s).length=n p := by
    rw [SigmaReplayQueue.pack,enc_len,SigmaReplayQueue.lengths fit];rfl
  rw [pipeline,Machine.run_andThenLin,law _ _ _ _ hb hw,PMF.pure_bind,Machine.run_andThenLin]
  have r := routing (n p) [] (.framed .input) (SigmaReplayQueue.pack s) len
  change (routeN _ _ _).M.run _=_ at r
  rw [r,PMF.pure_bind]
  simpa only [eval,frame_id,SigmaReplayLoop.framed,encodeTuple_cons,encodeTuple_nil,List.append_nil] using SigmaReplayClosedQueue.execution p hp width s fit

theorem pipeline_uniform : ∃ K e : ℕ,∀ p : Params,(pipeline p).cost≤K*(SigmaReplayClosedQueue.size p+1)^e := by
  let z := SigmaReplayClosedQueue.size
  have b : Poly z Params.slots := linear (fun p => by unfold z SigmaReplayClosedQueue.size;omega)
  have a : Poly z Params.width := linear (fun p => by unfold z SigmaReplayClosedQueue.size;omega)
  have j : Poly z (fun p => p.base.j) := linear (fun p => by unfold z SigmaReplayClosedQueue.size SigmaReplayClosedSplice.size;omega)
  obtain ⟨K,e,H⟩ := uniform
  have init : Poly z (fun p => (SigmaSessionInitTape.machine p.slots p.base.j p.width).cost) :=
    (((MerkleBounds.const K).mul ((((b.add j).add a).add (MerkleBounds.const 1)).pow e))).of_le (fun _ => H ..)
  have ln : Poly z (fun p => n p) := by
    simp only [n,SigmaReplayLoop.length,SigmaReplayQueue.widths,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have router : Poly z (fun p => (routeN (n p) [] (.framed .input)).bound) := by
    apply wire ln
    simp only [width]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have q : Poly z (fun p => (SigmaReplayClosedQueue.machine p).cost) := SigmaReplayClosedQueue.uniform
  have chain {a b : Params → Machine} (ha : Poly z (fun i => (a i).cost)) (hb : Poly z (fun i => (b i).cost)) :
      Poly z (fun i => ((a i).andThenLin (b i)).cost) :=
    (((MerkleBounds.const 500000).mul ha).mul hb).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
  exact chain init (chain (router.of_le (fun _ => Stage.cost _)) q)

end Foundations.SigmaSessionInitCost
