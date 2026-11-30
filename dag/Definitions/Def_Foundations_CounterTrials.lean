import Definitions.Def_Foundations_TokenPrediction
/-! Boneh–Shoup Theorem 18.4, p. 735. Draw one counter stream with one uniform secret key. At its specified epoch each machine sees only the earlier tokens. Stop after the first success. The attempt list can include repeated epochs. Verification feedback before success is always rejection. -/
namespace Foundations.CounterTrials
open SigabaNeo Cslib SigabaNeo.Lattices.Algo PRFOutputBlocks
abbrev Word := List Bool
def pts (w t : ℕ) := (List.range t).map (toBits w)
theorem ofFn_pts (w t : ℕ) :
    (List.ofFn fun i : Fin t => toBits w i.val) = pts w t := by
  apply List.ext_getElem <;> simp [pts]
noncomputable def tokens (p : PRF.Params) (I : Impl PRF.sig) (n : ℕ) :=
    (uniformWord p.keyLen).bind fun k => collect p (PRF.eval p I k) (pts p.inLen n)
theorem agree (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q : ℕ) (ht : q+1≤2^p.inLen) :
    TokenPrediction.stream s p I q ht = tokens p I (q+1) := by
  rw [TokenPrediction.issued_stream];simp only [tokens,ofFn_pts]

theorem collect_prefix (p : PRF.Params) (g : Word → PMF Word)
    (wf : ∀ x : Word,x.length=p.inLen → ∀ y∈(g x).support,y.length=p.outLen)
    (xs ys : List Word) (hx : ∀ x∈xs,x.length=p.inLen) :
    (collect p g (xs++ys)).map (List.take (xs.length*p.outLen)) = collect p g xs := by
  induction xs with
  | nil =>
    simp only [List.nil_append,List.length_nil,zero_mul,collect]
    change (collect p g ys).map (fun _ => []) = _
    exact PMF.map_const _ _
  | cons x xs ih =>
    have h := hx x (.head _)
    simp only [List.cons_append,collect,PRF.evalOracle,h,if_true,PMF.map_comp,PMF.map_bind,List.length_cons,Nat.succ_mul]
    apply Probability.PMF.bind_congr_on_support
    intro z hz
    have hz' : z ∈ (g x).support := by simpa [Function.comp_def,PMF.map_id] using hz
    have hlen := wf x h z hz'
    rw [← ih (fun u hu => hx _ (.tail _ hu)),PMF.map_comp]
    congr 1;funext v
    simp [Function.comp_def,List.take_append,hlen,Nat.add_comm, List.take_of_length_le]

theorem marginal (p : PRF.Params) (I : Impl PRF.sig) (n q : ℕ) (h : q≤n)
    (hf : PRF.WellFormed p I) :
    (tokens p I n).map (List.take (q*p.outLen)) = tokens p I q := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tokens,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have split : pts p.inLen (q+l) = pts p.inLen q ++ (List.range' q l).map (toBits p.inLen) := by
    simp [pts,List.range_add,List.range'_eq_map_range]
  rw [split]
  have eq := collect_prefix p (PRF.eval p I k) (fun x hx => hf k x (BitString.length_of_mem_support_uniformList hk) hx)
    (pts p.inLen q) ((List.range' q l).map (toBits p.inLen)) (by simp [pts])
  simpa [pts] using eq
abbrev Attempt := ℕ × Machine
noncomputable def checkOne (m : ℕ) (a : Attempt) (r : Word) : PMF Word :=
  let recent := r.take ((a.1+1)*m)
  (a.2.run (recent.take (a.1*m))).map fun z => [decide (z = recent.drop (a.1*m))]
noncomputable def checkAll (m : ℕ) (r : Word) : List Attempt → PMF Word
  | [] => PMF.pure [false]
  | a::as => (checkOne m a r).bind fun b => if b=[true] then PMF.pure [true] else checkAll m r as

theorem union_bound (m : ℕ) (r : Word) (as : List Attempt) :
    checkAll m r as [true] ≤ (as.map fun a => checkOne m a r [true]).sum := by
  induction as with
  | nil => simp [checkAll,PMF.pure_apply]
  | cons a as ih =>
    let μ := checkOne m a r
    let δ := checkAll m r as [true]
    have e : checkAll m r (a::as) [true] ≤ μ [true]+δ := by
      rw [checkAll,PMF.bind_apply]
      calc _ ≤ ∑' b, ((if b=[true] then μ b else 0) + μ b*δ) := by
                  apply tsum_le_tsum;intro b
                  by_cases hb : b=[true] <;> simp [hb,μ,δ,PMF.pure_apply]
           _ = _ := by simp [tsum_add,ENNReal.tsum_mul_right]
    exact e.trans (add_le_add le_rfl ih)

noncomputable def success (p : PRF.Params) (I : Impl PRF.sig) (n : ℕ) (as : List Attempt) :=
  ((tokens p I n).bind fun r => checkAll p.outLen r as) [true]
theorem sum_mass (μ : PMF Word) (m : ℕ) (as : List Attempt) :
    (μ.bind (fun r => checkAll m r as)) [true] ≤ (as.map fun a => (μ.bind (checkOne m a)) [true]).sum := by
  rw [PMF.bind_apply]
  calc _ ≤ ∑' r, μ r*(as.map fun a => checkOne m a r [true]).sum := by
            apply tsum_le_tsum;intro r;exact mul_le_mul_right (union_bound ..) _
       _ = _ := by
            induction as with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons,List.sum_cons,mul_add,tsum_add,ih,PMF.bind_apply]

theorem one_mass (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (n : ℕ) (a : Attempt)
    (hq : a.1<n) (ht : n≤2^p.inLen) (hf : PRF.WellFormed p I) :
    (tokens p I n).bind (checkOne p.outLen a) =
      TokenPrediction.predict a.2 (a.1*p.outLen) (TokenPrediction.stream s p I a.1 (by omega)) := by
  rw [agree,TokenPrediction.predict,← marginal p I n (a.1+1) (by omega) hf,PMF.bind_map]
  rfl

noncomputable def loss (s : ℕ) (p : PRF.Params) (a : Attempt) : ℝ :=
  let g := PRFOutputBlocks.params s p (a.1+1)
  let c := TokenPrediction.bound (Turing.MultiTapeTM.frame (PRG.paramsWord g)).length (a.1*p.outLen) p.outLen a.2.cost
  1/(2:ℝ)^p.outLen + Real.sqrt (c/(2:ℝ)^s)

theorem many (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (n : ℕ) (as : List Attempt)
    (ht : n≤2^p.inLen) (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (inRange : ∀ a∈as,a.1<n)
    (bits : ∀ a, ∀ ha : a∈as, 2^s * TokenPrediction.factor s p a.1 ((inRange a ha).trans_le ht) ≤ 2^p.secBits) :
    (success p I n as).toReal ≤ (as.map (loss s p)).sum := by
  let μ := tokens p I n
  let v (a : Attempt) := (μ.bind (checkOne p.outLen a)) [true]
  have f (a : Attempt) : v a ≠ ⊤ := PMF.apply_ne_top _ _
  have b (a : Attempt) (ha : a∈as) : (v a).toReal ≤ loss s p a := by
    change (((tokens p I n).bind (checkOne p.outLen a)) [true]).toReal ≤ _
    rw [one_mass s p I n a (inRange a ha) ht hf]
    exact TokenPrediction.fresh s p I a.1 ((inRange a ha).trans_le ht) hf hs (bits a ha) a.2
  have sf (l : List Attempt) : (l.map v).sum ≠ ⊤ := by
    induction l with
    | nil => simp
    | cons a l ih => simp [f,ih]
  have h := ENNReal.toReal_mono (sf as) (sum_mass μ p.outLen as)
  apply h.trans
  change (as.map v).sum.toReal ≤ _
  clear h inRange bits
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,ENNReal.toReal_add (f a) (sf as)]
    exact add_le_add (b a (.head _)) (ih (fun a ha => b a (.tail _ ha)))

end Foundations.CounterTrials
