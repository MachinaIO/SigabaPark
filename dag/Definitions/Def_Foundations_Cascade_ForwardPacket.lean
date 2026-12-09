import Definitions.Def_Foundations_Cascade_ForwardReduction

/-! # Preparing and resuming a cascade query

The level determines the unique host word before looking up the node kind.
All other branches can ignore the host response. The continuation carries
the sampled indices and the two tables, including on the first query.
-/
namespace Foundations.Cascade.ForwardPacket
open SigabaNeo Cslib LazySim NMAC PrivateState LazyChildren NodeDispatch
abbrev Context := (ℕ × ℕ) × (PfTab × Nodes)

noncomputable def query (n w : ℕ) (q : Word) : Word :=
  match decodeBy PrefixFreePRF.tupleEmb q with
  | some xs => (xs.getD w []).take n
  | none => []

theorem query_bound (n w : ℕ) (q : Word) : (query n w q).length ≤ n := by
  unfold query
  split <;> simp [List.length_take]

noncomputable def prepare (ell t1 t2 n : ℕ) (code : Context → Word) (q : Word) (st : Private) :=
  (start (indices ell t1 t2) ([],[]) st).map fun ctx => (query n ctx.1.1 q,code ctx)

noncomputable def localStep (s k n ell s' T : ℕ) (f : Impl PRF.sig) (q a : Word) (ctx : Context) :=
  (BoundedDispatch.capped T (pfW (cp (prfP s k n) ell s')
    (dispatch s k n ell ctx.1.1 ctx.1.2 f (fun _ => a))) (0,q) ctx.2).map
    fun r => (r.1,some (ctx.1,r.2))

theorem runCell_congr (s k n ell : ℕ) (f : Impl PRF.sig) (V W : Word → Word) (x : Word)
    (xs : List Word) (c : Cell) (h : x.length=n → V x=W x) :
    runCell s k n ell f V x xs c = runCell s k n ell f W x xs c := by
  cases c with
  | inl _ => rfl
  | inr o => cases o with
    | some _ => rfl
    | none => by_cases hx : x.length=n <;> simp [runCell,PRF.evalOracle,hx,h]

theorem dispatch_congr (s k n ell w i : ℕ) (f : Impl PRF.sig) (V W : Word → Word)
    (xs : List Word) (ts : Nodes) (h : (xs.getD w []).length=n → V (xs.getD w [])=W (xs.getD w [])) :
    dispatch s k n ell w i f V xs ts = dispatch s k n ell w i f W xs ts := by
  unfold dispatch
  split
  · rfl
  · apply Probability.PMF.bind_congr_on_support
    intro c _
    rw [runCell_congr s k n ell f V W _ _ c h]

theorem query_step (s k n ell s' T : ℕ) (f : Impl PRF.sig) (V : Word → Word)
    (o : Fin 1) (q : Word) (ctx : Context) :
    localStep s k n ell s' T f q (ForwardReduction.hostAnswer n V (query n ctx.1.1 q)) ctx =
      (BoundedDispatch.capped T (pfW (cp (prfP s k n) ell s')
        (dispatch s k n ell ctx.1.1 ctx.1.2 f V)) (o,q) ctx.2).map
        (fun r => (r.1,some (ctx.1,r.2))) := by
  unfold localStep
  congr 1
  unfold BoundedDispatch.capped
  split
  · unfold pfW
    cases hd : decodeBy PrefixFreePRF.tupleEmb q with
    | none => rfl
    | some xs =>
      simp only
      split
      · split
        · rfl
        · rw [dispatch_congr s k n ell ctx.1.1 ctx.1.2 f _ V xs ctx.2.2 (by
            intro hx
            rw [query,hd]; dsimp only; rw [List.take_of_length_le hx.le]; exact if_pos hx)]
      · rfl
  · rfl

theorem step (s k n ell s' t1 t2 T : ℕ) (f : Impl PRF.sig)
    (code : Context → Word) (read : Word → Context) (left : Function.LeftInverse read code)
    (V : Word → Word) (o : Fin 1) (q : Word) (st : Private) :
    (prepare ell t1 t2 n code q st).bind (fun z =>
      localStep s k n ell s' T f q (ForwardReduction.hostAnswer n V z.1) (read z.2)) =
        BoundedDispatch.oracle s k n ell s' t1 t2 T f V (o,q) st := by
  rw [prepare,PMF.bind_map]
  unfold BoundedDispatch.oracle handler visit
  apply Probability.PMF.bind_congr_on_support
  intro ctx _
  change localStep _ _ _ _ _ _ _ _ _ (read (code ctx)) = _
  rw [left,query_step s k n ell s' T f V o,PMF.map_comp]
  rfl

end Foundations.Cascade.ForwardPacket
