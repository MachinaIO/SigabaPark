import Definitions.Def_Foundations_SessionSplice
import Definitions.Def_Foundations_RevocationTreeBatch

/-! # Private set intersection from computationally private honest OPRF sessions
Boneh–Shoup §12.9, pp. 511–512. Each invocation uses fresh local coins
under the same PRF key. An honest local transcript is a word. The
single-session hypothesis holds at each fixed key and input. All other
transcripts and the tag header are charged as auxiliary strings in the
single-session reduction; their contents need not be uniformly distributed.
-/
namespace Foundations.IntersectionComputational
open SigabaNeo Cslib IntersectionSessions SessionSplice
open scoped ENNReal

noncomputable def extendTrace (μ : PMF Wd) (t : Trace) := μ.map (fun w => t++[w])
def render {u m : ℕ} (header : View u m → Wd) (z : View u m × Trace) :=
  header z.1 ++ encodeTuple z.2

theorem fold_game {I : Type} (μ : I → PMF Wd) (is : List I) (x : Wd) (t : Trace) (A : Machine) :
    (fold (fun i => extendTrace (μ i)) is t).bind (fun r => A.run (x++encodeTuple r)) =
      game μ is (x++encodeTuple t) A := by
  induction is generalizing t with
  | nil => simp [fold,game,stream]
  | cons i is ih =>
    simp only [fold,extendTrace,PMF.bind_bind,PMF.bind_map,cons_game]
    congr 1
    funext w
    rw [Function.comp_apply,ih]
    simp [RevocationTree.Batch.encode_append,SigabaNeo.Tape.Prog.encodeTuple_single,List.append_assoc]

noncomputable def protocol {u v : ℕ} (p : PRF.Params)
    (ids : Index u v → BitString p.inLen) (overlap : Finset (Fin u))
    (F : Wd → PRF.Funs p.inLen p.outLen) (session : Wd → BitString p.inLen → PMF Wd)
    (header : View u p.outLen → Wd) (A : Machine) :=
  decision (render header) A (real p ids overlap F (fun k x => extendTrace (session k x)))

theorem protocol_law {u v : ℕ} (p : PRF.Params)
    (ids : Index u v → BitString p.inLen) (overlap : Finset (Fin u))
    (F : Wd → PRF.Funs p.inLen p.outLen) (session : Wd → BitString p.inLen → PMF Wd)
    (header : View u p.outLen → Wd) (A : Machine) :
    protocol p ids overlap F session header A = (uniformWord p.keyLen).bind (fun k =>
      game (fun i => session k (ids (.inl i))) (List.ofFn id)
        (header (IntersectionTagView.view overlap (F k ∘ ids))) A) := by
  simp only [protocol,decision,real,attach,PMF.bind_bind,PMF.bind_map]
  congr 1
  funext k
  simpa [render,Function.comp_def,SigabaNeo.Tape.Prog.encodeTuple_nil] using
    fold_game (fun i => session k (ids (.inl i))) (List.ofFn id)
      (header (IntersectionTagView.view overlap (F k ∘ ids))) [] A

theorem honest_client {u v : ℕ} (p : PRF.Params) (I : Impl PRF.sig) (hprf : PRF.Secure p I)
    (ids : Index u v → BitString p.inLen) (hi : Function.Injective ids) (overlap : Finset (Fin u))
    (F : Wd → PRF.Funs p.inLen p.outLen)
    (eval : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, PRF.eval p I k (PRF.funWord x) =
      PMF.pure (PRF.funWord (F k x)))
    (session : Wd → BitString p.inLen → PMF Wd) (sim : BitString p.inLen → BitString p.outLen → PMF Wd)
    (d N H : ℕ) (hm : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, fits N (session k x))
    (hn : ∀ x y, fits N (sim x y))
    (hs : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, localBits d (session k x) (sim x (F k x)))
    (header : View u p.outLen → Wd) (hh : ∀ z : Index u v → BitString p.outLen, (header (IntersectionTagView.view overlap z)).length ≤ H)
    (P A : Machine) (hp : IntersectionOracle.Realizes p ids overlap
      (fun x y => extendTrace (sim x y)) (render header) P) :
    |accept (protocol p ids overlap F session header A) -
      accept (decision (render header) A (simulator v p.outLen overlap (ids ∘ Sum.inl)
        (fun x y => extendTrace (sim x y))))| ≤
        u*delta d N (H+u*(2*N+1)) A +
        Real.sqrt ((IntersectionOracle.overhead p ids hi P : ℝ)*A.cost / 2^p.secBits) := by
  let mid := fun k x => sim x (F k x)
  have hop : |accept (protocol p ids overlap F session header A) -
      accept (protocol p ids overlap F mid header A)| ≤ u*delta d N (H+u*(2*N+1)) A := by
    rw [protocol_law,protocol_law]
    apply CSKit.abs_outer_bind_sub_le
    intro k hk
    simpa only [List.length_ofFn,accept,prob] using SessionSplice.hybrid d N (H+u*(2*N+1))
      (fun i : Fin u => session k (ids (.inl i))) (fun i => mid k (ids (.inl i)))
      (fun i => hm k hk _) (fun i => hn _ _) (fun i => hs k hk _) (List.ofFn id)
      (header (IntersectionTagView.view overlap (F k ∘ ids))) A (by simp only [List.length_ofFn]; gcongr; exact hh _)
  have prf := IntersectionOracle.privacy p I hprf ids hi overlap F eval
    (fun k x => extendTrace (mid k x)) (fun x y => extendTrace (sim x y)) 0 le_rfl
    (fun k _ x t => by simpa [mid] using Cslib.Probability.CloseTo.refl (extendTrace (mid k x) t))
    (render header) P A hp
  exact (abs_sub_le _ (accept (protocol p ids overlap F mid header A)) _).trans
    (add_le_add hop (by simpa [protocol,accept] using prf))

theorem honest_server {n : ℕ} (d N H : ℕ) (xs : List (BitString n))
    (session : BitString n → PMF Wd) (sim : PMF Wd) (hm : ∀ x, fits N (session x))
    (hn : fits N sim) (hs : ∀ x, localBits d (session x) sim) (own : Wd) (ho : own.length ≤ H) (A : Machine) :
    |accept (game session xs own A) -
      accept (game (fun _ : Unit => sim) (List.replicate xs.length ()) own A)| ≤
      xs.length*delta d N (H+xs.length*(2*N+1)) A := by
  have he : stream (fun _ : BitString n => sim) xs = stream (fun _ : Unit => sim) (List.replicate xs.length ()) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [stream,List.replicate_succ,ih]
  have h := hybrid d N (H+xs.length*(2*N+1)) session (fun _ => sim) hm (fun _ => hn) hs xs own A (by omega)
  simpa only [game,he] using h

end Foundations.IntersectionComputational
