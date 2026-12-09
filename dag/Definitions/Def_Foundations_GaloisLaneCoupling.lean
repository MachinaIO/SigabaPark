import Definitions.Def_Foundations_GaloisVariableTranscript

/-! Stop at the first reused counter lane, including the reserved hash-key
lane. Up to that stopping time an adaptive shared-table experiment has
exactly the fresh-ciphertext and fresh-prefix transcript, even though the lane
chosen by the next IV depends on the GHASH key. -/
namespace Foundations.GaloisLaneCoupling
open SigabaNeo Cslib Probability.PMF GaloisPolynomial GaloisConcreteField GaloisBlockQueries
open GaloisPrefixBound GaloisHashedIV GaloisAdaptiveDomains GaloisVariableTranscript
abbrev High := BitString 96
abbrev Low := BitString 32
abbrev Lane := Low → R
abbrev Table := High → Lane
def hi (x : Bits) : High := (coordinates 96 32 rfl x).1
def lo (x : Bits) : Low := (coordinates 96 32 rfl x).2
def joined (f : Table) (x : Bits) := f (hi x) (lo x)
noncomputable def locus (h : R) (v : NonceBytes) := hi (initial h v)
theorem stable (x : Bits) (i : GaloisVariableRound.Slot) : hi (GaloisVariableRound.position x i)=hi x := by
  cases i with
  | none => rfl
  | some i => exact GaloisVariableCounter.high x _
theorem low_inj (x : Bits) : Function.Injective (fun i => lo (GaloisVariableRound.position x i)) := by
  intro a b eq
  apply GaloisVariableRound.injective x
  apply (coordinates 96 32 rfl).injective
  exact Prod.ext ((stable x a).trans (stable x b).symm) eq

noncomputable def reply (t u : ℕ) (hw : t+u=128) (h : R) (x : Bits) (p : Packet) (r : Lane) :=
  GaloisVariableRound.answer t u hw h x p (r ∘ lo)

theorem restrict_law (t u : ℕ) (hw : t+u=128) (h : R) (x : Bits) (p : Packet) (f : Table) :
    GaloisVariableRound.answer t u hw h x p (joined f)=reply t u hw h x p (f (hi x)) := by
  unfold reply GaloisVariableRound.answer
  have eq : joined f ∘ GaloisVariableRound.position x = (f (hi x) ∘ lo) ∘ GaloisVariableRound.position x := by
    funext i
    simp only [Function.comp_apply,joined,stable]
  rw [eq]

theorem response (t u : ℕ) (hw : t+u=128) (h : R) (x : Bits) (p : Packet) :
    (uniformOfFintype Lane).map (reply t u hw h x p) =
    (GaloisFreshStream.uniformAnswer p).map (fun z => (z.1,tagPrefix t u hw z.2)) := by
  let out := fun v : GaloisVariableRound.Slot → R =>
    let z := GaloisFreshStream.answer h p (GaloisVariableRound.row v)
    (z.1,tagPrefix t u hw z.2)
  rw [← GaloisVariableRound.fresh t u hw h x p]
  change (uniformOfFintype Lane).map (fun r => out (r ∘ (fun i => lo (GaloisVariableRound.position x i)))) =
    (uniformOfFintype (Bits → R)).map (fun f => out (f ∘ GaloisVariableRound.position x))
  have e := uniformOfFintype_map_comp (R:=R) (low_inj x)
  have e' := uniformOfFintype_map_comp (R:=R) (GaloisVariableRound.injective x)
  simpa only [PMF.map_comp,Function.comp_def] using congrArg (PMF.map out) (e.trans e'.symm)

abbrev Source (t : ℕ) := NonceBytes → Packet → PMF (GaloisLengths.Input × BitString t)
noncomputable def stopped {t L : ℕ} (h : R) (ask : Policy t L) (serve : Source t) :
    ℕ → History t → List High → PMF (Option (History t))
  | 0,l,_ => PMF.pure (some l)
  | q+1,l,used => (ProbComp.eval (ask l)).bind fun (v,p) =>
    if locus h v ∈ used then PMF.pure none else (serve v p.val).bind fun z =>
      stopped h ask serve q ((v,z)::l) (locus h v::used)

noncomputable def real (t u : ℕ) (hw : t+u=128) (h : R) (f : Table) : Source t :=
  fun v p => PMF.pure (GaloisVariableRound.answer t u hw h (initial h v) p (joined f))
noncomputable def ideal (t u : ℕ) (hw : t+u=128) : Source t :=
  fun _ p => (GaloisFreshStream.uniformAnswer p).map fun z => (z.1,tagPrefix t u hw z.2)

theorem simulate {t L : ℕ} (u : ℕ) (hw : t+u=128) (h : R) (ask : Policy t L) (q : ℕ)
    (l : History t) (used : List High) (cache : High → Option Lane)
    (consistent : ∀ n, n∈used ↔ (cache n).isSome=true) :
    (RandomOracle.complete (fun _ : High => uniformOfFintype Lane) cache).bind
      (fun f => stopped h ask (real t u hw h f) q l used)=stopped h ask (ideal t u hw) q l used := by
  induction q generalizing l used cache with
  | zero => simp [stopped]
  | succ q ih =>
    simp only [stopped]
    rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext req
    rcases req with ⟨v,p⟩
    by_cases hit : locus h v∈used
    · simp [hit]
    · simp only [hit,ite_false,real,PMF.pure_bind,restrict_law]
      have hc : cache (locus h v)=none := by
        cases e : cache (locus h v) with
        | none => rfl
        | some r => exact False.elim (hit ((consistent _).mpr (by simp [e])))
      let next := fun (r : Lane) (f : Table) => stopped h ask (real t u hw h f) q
        ((v,reply t u hw h (initial h v) p.val r)::l) (locus h v::used)
      have eq := congrArg (fun μ : PMF (Lane × Table) => μ.bind (fun z => next z.1 z.2))
        (RandomOracle.answer_complete (fun _ : High => uniformOfFintype Lane) cache (locus h v))
      simp only [monad_bind_eq_bind,RandomOracle.answer_of_none _ _ _ hc,PMF.bind_map,PMF.bind_bind,Function.comp_def] at eq
      change (RandomOracle.complete _ cache).bind (fun f => next (f (locus h v)) f) = _
      rw [← eq]
      unfold ideal
      rw [← response t u hw h (initial h v) p.val,PMF.bind_map]
      apply congrArg (PMF.bind _)
      funext r
      apply ih
      intro n
      by_cases hn : n=locus h v
      · simp [hn]
      · simp [hn,Function.update_of_ne,consistent]
def zeroBits : Bits := fun _ => false
noncomputable def encodeTable : (Bits → Bits) ≃ Table where
  toFun g := fun x y => bits.symm (g ((coordinates 96 32 rfl).symm (x,y)))
  invFun f := fun x => bits (joined f x)
  left_inv g := by funext x; simp [joined,hi,lo]
  right_inv f := by funext x y; simp [joined,hi,lo]

theorem retains {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :
    (uniformOfFintype (Bits → Bits)).bind (fun g =>
      let h := bits.symm (g zeroBits)
      (stopped h ask (fun v p => PMF.pure (GaloisVariableRound.answer t u hw h (initial h v) p (bits.symm ∘ g)))
        q [] [hi zeroBits]).map (h,·)) =
    (uniformOfFintype R).bind (fun h => (stopped h ask (ideal t u hw) q [] [hi zeroBits]).map (h,·)) := by
  let a := hi zeroBits
  let b := lo zeroBits
  let play := fun (r : Lane) (f : Table) => (stopped (r b) ask (real t u hw (r b) f) q [] [a]).map (r b,·)
  have orig : (uniformOfFintype (Bits → Bits)).bind (fun g =>
      let h := bits.symm (g zeroBits)
      (stopped h ask (fun v p => PMF.pure (GaloisVariableRound.answer t u hw h (initial h v) p (bits.symm ∘ g))) q [] [a]).map (h,·)) =
      (uniformOfFintype Table).bind (fun f => play (f a) f) := by
    rw [← uniformOfFintype_map_equiv encodeTable,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext g
    have eq : joined (encodeTable g)=bits.symm ∘ g := by funext x; simp [encodeTable,joined,hi,lo,Function.comp_def]
    have e := congrFun eq zeroBits
    change (encodeTable g) a b=bits.symm (g zeroBits) at e
    simp only [play,e,Function.comp_def]
    unfold real
    rw [eq]
    rfl
  rw [orig]
  have eq := congrArg (fun μ : PMF (Lane × Table) => μ.bind (fun z => play z.1 z.2))
    (RandomOracle.answer_complete (fun _ : High => uniformOfFintype Lane) (fun _ => none) a)
  simp only [monad_bind_eq_bind,RandomOracle.answer_of_none (fun _ : High => uniformOfFintype Lane) (fun _ => (none : Option Lane)) a rfl,RandomOracle.complete_empty,
    pi_uniformOfFintype,PMF.bind_map,PMF.bind_bind,Function.comp_def] at eq
  rw [← eq]
  have coin : (uniformOfFintype Lane).map (fun r => r b) = uniformOfFintype R := by
    rw [← pi_uniformOfFintype]
    apply pi_map_eval
  rw [← coin,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext r
  unfold play
  rw [← PMF.map_bind]
  apply congrArg (PMF.map _)
  apply simulate
  intro n
  by_cases hn : n=a <;> simp [hn,Function.update_of_ne]
theorem starts {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :
    (uniformOfFintype (Bits → Bits)).bind (fun g =>
      let h := bits.symm (g zeroBits)
      stopped h ask (fun v p => PMF.pure (GaloisVariableRound.answer t u hw h (initial h v) p (bits.symm ∘ g)))
        q [] [hi zeroBits]) =
    (uniformOfFintype R).bind (fun h => stopped h ask (ideal t u hw) q [] [hi zeroBits]) := by
  have eq := congrArg (PMF.map Prod.snd) (retains u hw ask q)
  simpa only [PMF.map_bind,PMF.map_comp,show ∀ h : R, Prod.snd ∘ (fun z : Option (History t) => (h,z))=id from fun _ => rfl,PMF.map_id] using eq
end Foundations.GaloisLaneCoupling
