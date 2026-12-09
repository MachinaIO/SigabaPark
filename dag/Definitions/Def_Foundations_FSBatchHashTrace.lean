import Definitions.Def_Foundations_FSBatchRecordAgreement

/-! # Fresh-address loss on the actual ordered signed ElGamal batch hash trace
The shared lazy oracle processes all parsed ciphertexts in order and skips
malformed entries. Reading one coordinate after any prefix has exactly its
original marginal, even when an earlier ciphertext in the batch used that
coordinate. The chance of accepting any nonidentity ciphertext at an originally
fresh in-domain address is at most the full batch size divided by the challenge-space size. -/
namespace Foundations.FSBatchHashTrace
open Cslib SigabaNeo ROM SigmaProtocol FSMixedDecrypt FSElGamalResponse DLog
open scoped ENNReal
noncomputable def read (h : ROM.Params) (q : Word) (s : ROM.State) := (ROM.hash h false q s).map Prod.fst
theorem read_eq (h : ROM.Params) (q : Word) (s : ROM.State) :
    read h q s=if q.length≤h.maxInput then (s.table.lookup q).elim (uniformWord h.outLen) PMF.pure else PMF.pure [] := by
  by_cases ok : q.length≤h.maxInput
  · cases e : s.table.lookup q with
    | none =>
      rw [read,hash_fresh _ _ _ _ ok e,PMF.map_comp]
      simp [ok,e,Function.comp_def];exact PMF.map_id _
    | some c => simp [read,hash_hit _ _ _ _ _ ok e,ok,e]
  · simp [read,ROM.hash,ok]
theorem stable (h : ROM.Params) (x q : Word) (s : ROM.State) :
    (ROM.hash h false x s).bind (fun r => read h q r.2)=read h q s := by
  by_cases ok : x.length≤h.maxInput
  · cases e : s.table.lookup x with
    | some c => simp [hash_hit _ _ _ _ _ ok e,read_eq,record]
    | none =>
      rw [hash_fresh _ _ _ _ ok e,PMF.bind_map]
      by_cases same : q=x
      · subst q
        simp [read_eq,record,program,Function.comp_def,ok,e,List.lookup_cons]
      · have eb : (q==x)=false := beq_eq_false_iff_ne.mpr same
        simp [read_eq,record,program,Function.comp_def,eb,List.lookup_cons,PMF.bind_const]
  · simp [ROM.hash,ok,read_eq,record]
noncomputable def scan (h : ROM.Params) : {m : ℕ} → (Fin m → Option Word) → ROM.Game (Fin m → Word)
  | 0,_,s => PMF.pure (Fin.elim0,s)
  | m+1,q,s =>
    let next := fun (c : Word) (s' : ROM.State) =>
      (scan h (fun i : Fin m => q i.succ) s').map fun r => (Fin.cons (α:=fun _ : Fin (m+1) => Word) c r.1,r.2)
    match q 0 with
    | none => next [] s
    | some x => (ROM.hash h false x s).bind fun r => next r.1 r.2
theorem marginal (h : ROM.Params) : ∀ {m : ℕ} (q : Fin m → Option Word) (s : ROM.State) (i : Fin m),
    (scan h q s).map (fun r => r.1 i)=(q i).elim (PMF.pure []) (fun x => read h x s)
  | 0,_,_,i => Fin.elim0 i
  | m+1,q,s,i => by
    have constant {α β : Type} (μ : PMF α) (v : β) : μ.map (fun _ => v)=PMF.pure v := PMF.bind_const ..
    refine Fin.cases ?_ (fun j => ?_) i
    · cases e : q 0 with
      | none => simp [scan,e,PMF.map_comp,Function.comp_def,constant]
      | some x => simp [scan,e,PMF.map_bind,PMF.map_comp,Function.comp_def,constant,read,PMF.map]
    · cases e : q 0 with
      | none => simpa [scan,e,PMF.map_comp,Function.comp_def] using marginal h (fun j => q j.succ) s j
      | some x =>
        simp only [scan,e,PMF.map_bind,PMF.map_comp,Function.comp_def,Fin.cons_succ]
        simp_rw [marginal]
        cases f : q j.succ with
        | none => simp [f,PMF.bind_const]
        | some y => exact stable h x y s
variable (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params)
def freshWin (pk : Word) (s : ROM.State) (ct : Option (FSMixedDecrypt.Cipher P)) (c : Word) : Prop :=
  ∃ t,ct=some t ∧ (point P pk t).length≤h.maxInput ∧ s.table.lookup (point P pk t)=none ∧
    (t.v.val : ZMod P.p)≠1 ∧ IsChal p c ∧ checks P ((Schnorr.rel P).encY t.v) t.t c t.z=true

theorem bound (hv : P.Valid) (coins : ℕ) (cap : 2^p.chalLen≤P.q) (len : h.outLen=p.chalLen)
    {m : ℕ} (pk : Word) (s : ROM.State) (ct : Fin m → Option (FSMixedDecrypt.Cipher P)) :
    (scan h (fun i => (ct i).map (point P pk)) s).toOuterMeasure
      {r | ∃ i,freshWin P p h pk s (ct i) (r.1 i)} ≤ m*(1/2^p.chalLen) := by
  let μ := scan h (fun i => (ct i).map (point P pk)) s
  let E := fun i => {c | freshWin P p h pk s (ct i) c}
  change μ.toOuterMeasure {r | ∃ i,r.1 i ∈ E i}≤_
  rw [show {r : (Fin m → Word) × ROM.State | ∃ i,r.1 i∈E i}=⋃ i,(fun r => r.1 i) ⁻¹' E i by ext; simp]
  apply (MeasureTheory.measure_iUnion_le _).trans
  rw [tsum_fintype]
  calc _ ≤ ∑ i : Fin m,(1:ℝ≥0∞)/2^p.chalLen := by
          apply Finset.sum_le_sum;intro i _
          rw [←PMF.toOuterMeasure_map_apply]
          unfold μ
          rw [marginal]
          cases e : ct i with
          | none => simp [E,freshWin,e]
          | some t =>
            by_cases ok : (point P pk t).length≤h.maxInput ∧ s.table.lookup (point P pk t)=none ∧ (t.v.val : ZMod P.p)≠1
            · simp only [Option.map_some,Option.elim_some,read_eq,if_pos ok.1,ok.2.1,Option.elim_none,len]
              refine ((uniformWord p.chalLen).toOuterMeasure.mono (s₂:={c | IsChal p c ∧
                Accepting (R:=Schnorr.rel P) p (SchnorrM.SchnorrImpl.impl P p coins) t.v t.t c t.z}) ?_).trans
                (FSElGamalUnqueried.rare P hv p coins cap _ _ _ ok.2.2)
              intro c hc;obtain ⟨a,ea,_,_,_,l,k⟩ := hc;rw [e] at ea;cases ea
              exact ⟨l,(check P hv p coins cap _ _ _ _ l).mp k⟩
            · have empty : E i=∅ := by
                ext c;simp only [Set.mem_empty_iff_false,iff_false];rintro ⟨a,ea,l,k,nz,_⟩
                rw [e] at ea;cases ea;exact ok ⟨l,k,nz⟩
              simp [empty]
       _ = _ := by simp
end Foundations.FSBatchHashTrace
