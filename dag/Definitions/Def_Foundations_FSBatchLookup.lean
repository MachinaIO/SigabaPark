import Definitions.Def_Foundations_FSElGamalUnqueried

/-! # Shared-ROM batch verification without prior adversarial lookups
Evaluating a fixed batch at one shared table preserves every previously unseen
coordinate's uniform marginal. The joint law allows repetitions. This discharges
the marginal premise of the signed ElGamal fresh-ciphertext bound. -/
namespace Foundations.FSBatchLookup
open Cslib SigabaNeo ROM DLog SigmaProtocol SchnorrM.SchnorrImpl
open scoped ENNReal

noncomputable def peek (h : ROM.Params) (x : Word) (s : ROM.State) : PMF Word :=
  match s.table.lookup x with
  | none => uniformWord h.outLen
  | some v => PMF.pure v

theorem marginal (h : ROM.Params) (x : Word) (s : ROM.State) (good : x.length≤h.maxInput) :
    (ROM.hash h false x s).map Prod.fst=peek h x s := by
  cases e : s.table.lookup x with
  | none => rw [hash_fresh _ _ _ _ good e];simp only [peek,e,PMF.map_comp,Function.comp_def]; exact PMF.map_id _
  | some y => rw [hash_hit _ _ _ _ _ good e];simp [peek,e]

theorem step (h : ROM.Params) (u x : Word) (s : ROM.State) :
    (ROM.hash h false u s).bind (fun r => peek h x r.2)=peek h x s := by
  by_cases len : u.length≤h.maxInput
  · cases hu : s.table.lookup u with
    | some v => rw [hash_hit _ _ _ _ _ len hu,PMF.pure_bind];rfl
    | none =>
      rw [hash_fresh _ _ _ _ len hu,PMF.bind_map]
      by_cases eq : x=u
      · subst x; simp [Function.comp_def,peek,program,record,List.lookup,hu,PMF.bind_pure]
      · simp [Function.comp_def,peek,program,record,List.lookup,
          show (x==u)=false from beq_eq_false_iff_ne.mpr eq,PMF.bind_const]
  · simp [ROM.hash,len,record,peek]

noncomputable def collect (h : ROM.Params) : (m : ℕ) → (Fin m → Word) → ROM.State → PMF (Fin m → Word)
  | 0,_,_ => PMF.pure Fin.elim0
  | m+1,q,s => (ROM.hash h false (q 0) s).bind fun r =>
    (collect h m (q ∘ Fin.succ) r.2).map (Fin.cons r.1)

theorem lookup (h : ROM.Params) (m : ℕ) (q : Fin m → Word) (s : ROM.State) (i : Fin m)
    (fit : (q i).length≤h.maxInput) : (collect h m q s).map (fun a => a i)=peek h (q i) s := by
  induction m generalizing s with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    induction i using Fin.cases with
    | zero =>
      rw [collect,PMF.map_bind]
      simp only [PMF.map_comp,Function.comp_def,Fin.cons_zero,PMF.map_const]
      have const {α β : Type} (D : PMF α) (b : β) : D.map (fun _ => b)=PMF.pure b := PMF.map_const ..
      simpa only [const,← PMF.bind_pure_comp,Function.comp_def] using marginal h (q 0) s fit
    | succ i =>
      rw [collect,PMF.map_bind]
      simp only [PMF.map_comp,Function.comp_def,Fin.cons_succ]
      have each := fun st => ih (q ∘ Fin.succ) st i fit
      simp only [Function.comp_def] at each
      simpa only [each] using step h (q 0) (q i.succ) s

def addresses {m : ℕ} (P : ZpParams) (pk : Word) (v : Fin m → Schnorr.Stmt P) (e t : Fin m → Word) :=
  fun i => FSElGamalResponse.address pk ((Schnorr.rel P).encY (v i)) (e i) (t i)

theorem batch (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins : ℕ)
    (cap : 2^p.chalLen≤P.q) (h : ROM.Params) (hlen : h.outLen=p.chalLen) (s : ROM.State)
    (m : ℕ) (pk : Word) (v : Fin m → Schnorr.Stmt P) (e t z : Fin m → Word) :
    let q := addresses P pk v e t
    (collect h m q s).toOuterMeasure {r | ∃ i, (q i).length≤h.maxInput ∧ s.table.lookup (q i)=none ∧
      ((v i).val : ZMod P.p) ≠ 1 ∧ IsChal p (r i) ∧
      Accepting (R:=Schnorr.rel P) p (impl P p coins) (v i) (t i) (r i) (z i)} ≤ m*(1/2^p.chalLen) := by
  intro q
  let μ := collect h m q s
  let E := fun i : Fin m => {c : Word | (q i).length≤h.maxInput ∧ s.table.lookup (q i)=none ∧
      ((v i).val : ZMod P.p)≠1 ∧ IsChal p c ∧ Accepting (R:=Schnorr.rel P) p (impl P p coins) (v i) (t i) c (z i)}
  change μ.toOuterMeasure {r | ∃ i, r i ∈ E i} ≤ _
  rw [show {r : Fin m → Word | ∃ i, r i ∈ E i}=⋃ i, ((fun r => r i) ⁻¹' E i) by ext; simp]
  apply (MeasureTheory.measure_iUnion_le _).trans
  rw [tsum_fintype]
  calc _ ≤ ∑ _i : Fin m, (1:ℝ≥0∞)/2^p.chalLen := by
          apply Finset.sum_le_sum;intro i _
          by_cases eligible : (q i).length≤h.maxInput ∧ s.table.lookup (q i)=none ∧ ((v i).val : ZMod P.p)≠1
          · rw [← PMF.toOuterMeasure_map_apply,show μ.map (fun r => r i)=uniformWord p.chalLen by
                dsimp only [μ]; rw [lookup h _ q s i eligible.1,peek,eligible.2.1,hlen]]
            apply ((uniformWord p.chalLen).toOuterMeasure.mono (s₁:=E i) (s₂:={c | IsChal p c ∧ Accepting (R:=Schnorr.rel P) p (impl P p coins) (v i) (t i) c (z i)}) (fun c hc => hc.2.2.2)).trans
            exact FSElGamalUnqueried.rare P hv p coins cap (v i) (t i) (z i) eligible.2.2
          · have emp : E i=∅ := by
              ext c
              simp only [E,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
              exact fun a => eligible ⟨a.1,a.2.1,a.2.2.1⟩
            simp [emp]
       _ = _ := by simp
end Foundations.FSBatchLookup
