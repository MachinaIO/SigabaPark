import Definitions.Def_Foundations_Yao_GarblePrep
import Definitions.Def_Foundations_Yao_GroupTables
import Definitions.Def_Foundations_Yao_EvalMachine

/-! Run one shared two-PRF row machine on every prepared garbling job and
regroup its emitted rows into the exact honest garbled tables. -/

namespace Foundations.Yao.GarbleBatch

open SigabaNeo SigabaNeo.Tape Cslib Turing MultiTapeTM Garbling GarblePlan

def entry {p : Params} {κ : ℕ} (pw : List Bool) (ι j : ℕ) (F : List Bool → List Bool → List Bool)
    (ρ : Rand p κ) (g : ℕ × ℕ) (a b : Bool) : MaskLoop.Job :=
  (rowJob pw ι j ρ g a b,row ι p.inputs j g (rOf ρ) (fun w u z => F (kOf ρ w u) z)
    (tokOf (rOf ρ) (kOf ρ)) (fun _ _ => false) a b)

def entries {p : Params} {κ : ℕ} (pw : List Bool) (ι : ℕ) (F : List Bool → List Bool → List Bool) (ρ : Rand p κ) :
    ℕ → GateList → List MaskLoop.Job
  | _,[] => []
  | j,g::gs => let e := entry pw ι j F ρ g
    [e false false,e false true,e true false,e true true] ++ entries pw ι F ρ (j+1) gs

theorem inputs {p : Params} {κ : ℕ} (pw : List Bool) (ι : ℕ) (F : List Bool → List Bool → List Bool)
    (ρ : Rand p κ) (j : ℕ) (gs : GateList) :
    (entries pw ι F ρ j gs).map Prod.fst = GarblePrep.jobs pw ι ρ j gs := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih => simp [entries,GarblePrep.jobs,group,entry,ih]

theorem outputs {p : Params} {κ : ℕ} (pw : List Bool) (ι : ℕ) (F : List Bool → List Bool → List Bool)
    (ρ : Rand p κ) (j : ℕ) (gs : GateList) :
    encodeTuple ((entries pw ι F ρ j gs).map Prod.snd) =
      (tables ι p.inputs (rOf ρ) (fun w u z => F (kOf ρ w u) z)
        (tokOf (rOf ρ) (kOf ρ)) (fun _ _ => false) j gs).flatten := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih =>
    rw [entries,List.map_append,GarblePrep.enc_append,ih,tables,List.flatten_cons]
    rfl

private theorem one_ok {p : Params} {k κ ι : ℕ} {prf : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) prf F) (hw : PRF.WellFormed (prfParams k κ ι) prf)
    (ρ : Rand p κ) (j : ℕ) (g : ℕ × ℕ) (a b : Bool) (hj : j < p.gates) (B : ℕ)
    (hn : κ+1 ≤ B) (hi : ι+3 ≤ B) (hp : (EvalMachine.pw k κ ι).length ≤ B) :
    let q := entry (EvalMachine.pw k κ ι) ι j F ρ g a b
    (RowMachine.machine (prf.machine PRF.Alg.eval) k κ ι).run q.1 = PMF.pure (frame q.2) ∧
      q.1.length ≤ 36*B+21 ∧ q.2.length = κ+1 := by
  let A := rd p.inputs j g.1
  let D := rd p.inputs j g.2
  let C := p.inputs+1+j
  let u := xor a (rOf ρ A)
  let v := xor b (rOf ρ D)
  let ka := kOf ρ A u
  let kb := kOf ρ D v
  let plain := tokOf (rOf ρ) (kOf ρ) C (!(u && v))
  let z₀ := pt ι j a b false
  let z₁ := pt ι j a b true
  let W := EvalMachine.pw k κ ι
  have hC : C < nW p := by dsimp [C,nW];omega
  have ha : ka.length = κ := length_kOf _ ((rd_lt ..).trans hC) _
  have hb : kb.length = κ := length_kOf _ ((rd_lt ..).trans hC) _
  have hplain : plain.length = κ+1 := by simp [plain,tokOf,length_kOf ρ hC]
  have h₀ : z₀.length = ι+3 := length_pt ..
  have h₁ : z₁.length = ι+3 := length_pt ..
  have hA : active ρ A a = a::ka := by simp [active,ka,u,tokOf,Bool.xor_assoc]
  have hD : active ρ D b = b::kb := by simp [active,kb,v,tokOf,Bool.xor_assoc]
  let q := entry W ι j F ρ g a b
  have hq : q.1 = encodeTuple [encodeTuple [W,ka,z₀],encodeTuple [W,kb,z₁],plain] := by
    change GarbleJob.req W _ (active ρ A a) (active ρ D b) plain = _
    rw [hA,hD]; rfl
  have he : q.2 = xorW (xorW (F ka z₀) (F kb z₁)) plain := rfl
  change _ = PMF.pure (frame q.2) ∧ q.1.length ≤ _ ∧ q.2.length = _
  rw [hq,he]
  refine ⟨RowMachine.run_machine hc hw ka kb _ _ _ ha hb h₀ h₁ hplain,?_,?_⟩
  · simp only [PRFMAC.length_three,ha,hb,h₀,h₁,hplain]; change W.length ≤ B at hp;omega
  · rw [length_xorW,length_xorW,fLen_of hc hw _ _ ha h₀,fLen_of hc hw _ _ hb h₁,hplain,min_self,min_self]

private theorem all_ok {p : Params} {k κ ι : ℕ} {prf : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) prf F) (hw : PRF.WellFormed (prfParams k κ ι) prf)
    (ρ : Rand p κ) (j : ℕ) (gs : GateList) (hj : j+gs.length ≤ p.gates) (B : ℕ)
    (hn : κ+1 ≤ B) (hi : ι+3 ≤ B) (hp : (EvalMachine.pw k κ ι).length ≤ B) :
    ∀ q ∈ entries (EvalMachine.pw k κ ι) ι F ρ j gs,
      (RowMachine.machine (prf.machine PRF.Alg.eval) k κ ι).run q.1 = PMF.pure (frame q.2) ∧
      q.1.length ≤ 36*B+21 ∧ q.2.length = κ+1 := by
  induction gs generalizing j with
  | nil => simp [entries]
  | cons g gs ih =>
    intro q hq
    simp only [List.length_cons] at hj
    rcases List.mem_append.mp hq with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact one_ok hc hw ρ j g _ _ (by omega) B hn hi hp
    · exact ih (j+1) (by omega) q h

def batchBound (p : Params) (B : ℕ) := (4*p.gates)*(2*(36*B+21)+1) + (4*B+2)

noncomputable def machine (p : Params) (k κ ι B : ℕ) (M : Machine) :=
  MaskLoop.machine (RowMachine.machine M k κ ι) (GroupTables.machine (κ+1) p.gates B)
    (batchBound p B) (4*p.gates)

theorem run_machine {p : Params} {k κ ι : ℕ} {prf : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) prf F) (hw : PRF.WellFormed (prfParams k κ ι) prf)
    (f : Circuit) (hf : IsCircuit p f) (ρ : Rand p κ) (B : ℕ)
    (hn : κ+1 ≤ B) (hi : ι+3 ≤ B) (hp : (EvalMachine.pw k κ ι).length ≤ B)
    (hC : (encCircuit f).length ≤ B) (hbank : (encodeTuple (GarblePack.pairBank ρ)).length ≤ B)
    (hT : (encodeTuple (GarblePack.honestTables ι F f ρ)).length ≤ B) :
    let bank := encodeTuple (GarblePack.pairBank ρ)
    let pw := EvalMachine.pw k κ ι
    (machine p k κ ι B (prf.machine PRF.Alg.eval)).run (encodeTuple (GarblePrep.jobs pw ι ρ 0 f.gates) ++
      encodeTuple [encCircuit f,bank]) =
      PMF.pure (encodeTuple [encCircuit f,encodeTuple (GarblePack.honestTables ι F f ρ),bank]) := by
  intro bank pw
  let qs := entries pw ι F ρ 0 f.gates
  let acc := encodeTuple [encCircuit f,bank]
  have hall := all_ok hc hw ρ 0 f.gates (by simp [hf.1]) B hn hi hp
  have hl : qs.length = 4*p.gates := by
    have h := congrArg List.length (inputs pw ι F ρ 0 f.gates)
    simpa only [qs,List.length_map,GarblePrep.length_jobs,hf.1] using h
  have hb : MaskLoop.budget qs ≤ qs.length*(2*(36*B+21)+1) := by
    unfold MaskLoop.budget
    apply (List.sum_le_length_nsmul _ (2*(36*B+21)+1) ?_).trans (le_of_eq ?_)
    · intro z hz
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      have h := (hall q hq).2
      simp only [MultiTapeTM.length_frame]
      apply max_le <;> omega
    · simp [nsmul_eq_mul]
  have ha : acc.length ≤ 4*B+2 := by change bank.length ≤ B at hbank; dsimp only [acc];rw [PRFMAC.length_two];omega
  let ts := GarblePack.honestTables ι F f ρ
  have ht : ts.length = p.gates := (length_tables ..).trans hf.1
  have hm := MaskLoop.run_machine_acc (RowMachine.machine (prf.machine PRF.Alg.eval) k κ ι)
    (GroupTables.machine (κ+1) p.gates B) (batchBound p B) qs acc (fun q hq => (hall q hq).1)
    (by unfold batchBound;rw [← hl];exact Nat.add_le_add hb ha)
  rw [hl,inputs,outputs] at hm
  change _ = _ at hm
  have hpost := GroupTables.run_machine (κ+1) B (encCircuit f) bank ts
    (GarblePack.tableWidths ι F (fLen_of hc hw) ρ f.gates 0 (by simp [hf.1])) hC hbank hT
  rw [ht] at hpost
  exact hm.trans hpost

end Foundations.Yao.GarbleBatch
