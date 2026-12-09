import Definitions.Def_Foundations_GaloisReservedAddress
import CslibFrontier.Probability.Product.Resample

/-! Reserve only the zero primitive address while allowing the all-zero
96-bit IV to occupy its own nonwrapping counter lane. -/
namespace Foundations.GaloisReservedGame
open SigabaNeo Cslib Probability.PMF GaloisLaneCoupling GaloisBlockQueries GaloisHashedIV GaloisVariableTranscript
open GaloisPolynomial GaloisConcreteField GaloisAdaptiveDomains
noncomputable def lane (h : R) (v : NonceBytes) : Option High :=
  if v.val.length=12 ∨ locus h v≠hi zeroBits then some (locus h v) else none
noncomputable def stopped {t L : ℕ} (h : R) (ask : Policy t L) (serve : Source t) :
    ℕ → History t → List (Option High) → PMF (Option (History t))
  | 0,l,_ => PMF.pure (some l)
  | q+1,l,used => (ProbComp.eval (ask l)).bind fun (v,p) =>
    if lane h v ∈ used then PMF.pure none else (serve v p.val).bind fun z =>
      stopped h ask serve q ((v,z)::l) (lane h v::used)

noncomputable def patched (t u : ℕ) (hw : t+u=128) (h : R) (f : Table) : Source t :=
  fun v p => PMF.pure (GaloisVariableRound.answer t u hw h (initial h v) p (Function.update (joined f) zeroBits h))

theorem simulate {t L : ℕ} (u : ℕ) (hw : t+u=128) (h : R) (ask : Policy t L) (q : ℕ)
    (l : History t) (used : List (Option High)) (reserved : none∈used) (cache : High → Option Lane)
    (consistent : ∀ n, some n∈used ↔ (cache n).isSome=true) :
    (RandomOracle.complete (fun _ : High => uniformOfFintype Lane) cache).bind
      (fun f => stopped h ask (patched t u hw h f) q l used)=stopped h ask (ideal t u hw) q l used := by
  induction q generalizing l used cache with
  | zero => simp [stopped]
  | succ q ih =>
    simp only [stopped]
    rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext req
    rcases req with ⟨v,p⟩
    by_cases hit : lane h v∈used
    · simp [hit]
    · have ok : v.val.length=12 ∨ locus h v≠hi zeroBits := by
        by_contra no
        exact hit (by simpa [lane,no] using reserved)
      have reg : lane h v=some (locus h v) := if_pos ok
      simp only [hit,ite_false,patched,PMF.pure_bind,GaloisReservedAddress.update t u hw v h p.val _ _ ok,restrict_law]
      have hc : cache (locus h v)=none := by
        cases e : cache (locus h v) with
        | none => rfl
        | some r => exact False.elim (hit (reg ▸ (consistent _).mpr (by simp [e])))
      let next := fun (r : Lane) (f : Table) => stopped h ask (patched t u hw h f) q
        ((v,reply t u hw h (initial h v) p.val r)::l) (lane h v::used)
      have eq := congrArg (fun μ : PMF (Lane × Table) => μ.bind (fun z => next z.1 z.2))
        (RandomOracle.answer_complete (fun _ : High => uniformOfFintype Lane) cache (locus h v))
      simp only [monad_bind_eq_bind,RandomOracle.answer_of_none _ _ _ hc,PMF.bind_map,PMF.bind_bind,Function.comp_def] at eq
      change (RandomOracle.complete _ cache).bind (fun f => next (f (locus h v)) f) = _
      rw [← eq]
      unfold ideal
      rw [← response t u hw h (initial h v) p.val,PMF.bind_map]
      apply congrArg (PMF.bind _)
      funext r
      apply ih _ _ (List.mem_cons_of_mem _ reserved)
      intro n
      by_cases hn : n=locus h v
      · simp [reg,hn]
      · simp [reg,hn,Function.update_of_ne,consistent]
noncomputable def wrap (f : Bits → R) : Table := fun x y => f ((GaloisPrefixBound.coordinates 96 32 rfl).symm (x,y))
theorem joins (f : Bits → R) : joined (wrap f)=f := by funext x;simp [joined,wrap,hi,lo]
noncomputable def wrapEquiv : (Bits → R) ≃ Table :=
  ⟨wrap,joined,joins,by intro f;funext x y;simp [wrap,joined,hi,lo]⟩
noncomputable def codomain : (Bits → Bits) ≃ (Bits → R) := Equiv.arrowCongr (Equiv.refl _) bits.symm.toEquiv

theorem retained {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :
    (uniformOfFintype (Bits → Bits)).bind (fun g =>
      let h := bits.symm (g zeroBits)
      (stopped h ask (GaloisLaneSecurity.actual t u hw g) q [] [none]).map (h,·)) =
    (uniformOfFintype R).bind (fun h => (stopped h ask (ideal t u hw) q [] [none]).map (h,·)) := by
  let serve := fun (z : R × (Bits → R)) => (stopped z.1 ask (fun v p => PMF.pure
    (GaloisVariableRound.answer t u hw z.1 (initial z.1 v) p z.2)) q [] [none]).map (z.1,·)
  have eq := pi_bind_update_pair (fun _ : Bits => uniformOfFintype R) zeroBits
  simp only [pi_update_pure,pi_uniformOfFintype,PMF.map_comp,Function.comp_def] at eq
  have raw : (uniformOfFintype (Bits → Bits)).bind (fun g =>
      let h := bits.symm (g zeroBits)
      (stopped h ask (GaloisLaneSecurity.actual t u hw g) q [] [none]).map (h,·)) =
      ((uniformOfFintype (Bits → R)).map (fun f => (f zeroBits,f))).bind serve := by
    rw [← uniformOfFintype_map_equiv codomain,PMF.bind_map,PMF.bind_map]
    rfl
  rw [raw,← eq,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext h
  rw [PMF.bind_map]
  have e := simulate u hw h ask q [] [none] (by simp) (fun _ => none) (by simp)
  simp only [RandomOracle.complete_empty,pi_uniformOfFintype] at e
  rw [← e,PMF.map_bind,← uniformOfFintype_map_equiv wrapEquiv,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext f
  simp only [Function.comp_apply,serve,show wrapEquiv f=wrap f from rfl]
  unfold patched
  rw [joins]
end Foundations.GaloisReservedGame
