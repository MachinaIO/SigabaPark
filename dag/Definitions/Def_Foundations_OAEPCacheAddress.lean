import Definitions.Def_Foundations_OAEPSnapshotSlot
import Definitions.Def_Foundations_OAEPSlotExtraction
import Definitions.Def_Foundations_OAEPTableGrowth
/-! Extract an address suffix from the actual ROM execution on an arbitrary
input. The table comes from the same run as the selected address and raw
answer. This permits direct use on TDF challenge encodings. -/
namespace Foundations.OAEPCacheAddress
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM ROMKDF GGM GGMHM GlueP
open OAEPSnapshotSlot CacheEncoding Cascade.RedLookup
noncomputable def address (p : ROM.Params) (A : Machine 1) (j : ℕ) :=
  SlotTape.single (OAEPSnapshotSlot.machine p A j) 0
noncomputable def solver (p : ROM.Params) (A : Machine 1) (j k : ℕ) :=
  let B := address p A j
  B.andThenLin (pM (OAEPSlotExtraction.strip k) B.time)
noncomputable def execution (p : ROM.Params) (A : Machine 1) (input : Word) :=
  A.runWith (fun q => ROM.hash p true q.2) input empty
def keys (s : ROM.State) := s.table.map Prod.fst

private theorem row (s : ROM.State) (j : ℕ) :
    ∃ xs : List Word,(rows s).getD j []=encodeTuple xs ∧ xs.getD 0 []=(keys s).getD j [] := by
  cases eq : s.table[j]? with
  | none => exact ⟨[],by simp [rows,entries,List.getD_eq_getElem?_getD,eq,encodeTuple_nil],by simp [keys,List.getD_eq_getElem?_getD,eq]⟩
  | some v => exact ⟨[v.1,[false],v.2],by simp [rows,entries,List.getD_eq_getElem?_getD,eq,encE],
    by simp [keys,List.getD_eq_getElem?_getD,eq]⟩

theorem run_address (p : ROM.Params) (A : Machine 1) (j : ℕ) (input : Word) :
    (address p A j).run input=(execution p A input).map (fun z => (keys z.2).getD j []) := by
  rw [address,SlotTape.single,Machine.run_andThenLin,OAEPSnapshotSlot.law,PMF.bind_map,PMF.map]
  apply Probability.PMF.bind_congr_on_support;intro z hz
  obtain ⟨xs,eq,first⟩ := row z.2 j
  change (SlotTape.machine (OAEPSnapshotSlot.machine p A j).time 0).run ((rows z.2).getD j [])=_
  simp only [Function.comp_apply]
  rw [eq,←first];apply SlotTape.law
  apply ElGamalM.length_le_time_of_mem _ input
  rw [OAEPSnapshotSlot.law,←eq];exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩

theorem law (p : ROM.Params) (A : Machine 1) (j k : ℕ) (input : Word) :
    (solver p A j k).run input=(execution p A input).map (fun z => ((keys z.2).getD j []).drop k) := by
  rw [solver,Machine.run_andThenLin,run_address,PMF.bind_map,PMF.map]
  apply Probability.PMF.bind_congr_on_support;intro z hz
  have len : ((keys z.2).getD j []).length≤(address p A j).time := by
    apply ElGamalM.length_le_time_of_mem _ input
    rw [run_address];exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
  change (pM _ _).run ((keys z.2).getD j [])=_
  rw [run_pM (OAEPSlotExtraction.strip k) ⟨lf_dropL ..,trivial⟩
    (Bool.and_eq_true_iff.mpr ⟨cf_dropL ..,rfl⟩) _ _ len]
  simp [OAEPSlotExtraction.strip,run_seq,run_prim,Prim.apply,run_dropL,inputStore,Function.comp_def]

theorem budget (p : ROM.Params) (A : Machine 1) (input : Word) (z : Word × ROM.State)
    (hz : z∈(execution p A input).support) : (keys z.2).length≤A.time := by
  have step (q : Fin 1 × Word) (s : ROM.State) (_ : True) (r : Word × ROM.State)
      (hr : r∈(ROM.hash p true q.2 s).support) : True ∧ r.2.table.length≤s.table.length+1 :=
    ⟨trivial,OAEPTableGrowth.hash p true q.2 s r hr⟩
  have h := (GGM.final_mono _ (fun s : ROM.State => s.table.length) (fun _ => True) step A input empty trivial z hz).2
  simpa [keys,empty] using h

private theorem productCost (m x c : ℕ) :
    500000*(m*x)*(c*((m+4)*x)^2)=500000*m*c*(m+4)^2*x^3 := by ring

theorem uniform : ∃ C d : ℕ,∀ (p : ROM.Params) (A : Machine 1) (j k : ℕ),j≤A.time →
    (solver p A j k).cost≤C*(1+p.maxInput+p.outLen+A.cost+k)^d := by
  obtain ⟨K,e,bound⟩ := OAEPSnapshotSlot.uniform
  let M := (500000*KM*24^2)*(1+K)^5
  refine ⟨500000*M*KM*(M+4)^2,3*((e+1)*5),?_⟩
  intro p A j k hj
  let X := 1+p.maxInput+p.outLen+A.cost+k
  have one : 1≤X := by dsimp [X];omega
  have xpow : X≤X^((e+1)*5) := Nat.le_self_pow (by omega) _
  have up : (OAEPSnapshotSlot.machine p A j).cost≤K*X^(e+1) :=
    (bound p A j hj).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp [X];omega) _).trans
      (Nat.pow_le_pow_right one (Nat.le_succ e))))
  have one' : 1≤X^(e+1) := Nat.one_le_pow _ _ one
  have sz : 1+(OAEPSnapshotSlot.machine p A j).cost+0 ≤ (1+K)*X^(e+1) := by rw [Nat.add_mul,one_mul];omega
  have ad : (address p A j).cost≤M*X^((e+1)*5) := by
    apply (SlotTape.single_cost ..).trans
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sz 5)).trans_eq (by simp [M,mul_pow,←pow_mul,Nat.mul_assoc])
  have kfit : k+3≤4*X^((e+1)*5) := by
    have : k≤X := by dsimp [X];omega
    omega
  have fit : (address p A j).time+pcount (OAEPSlotExtraction.strip k)+1≤(M+4)*X^((e+1)*5) := by
    have := (address p A j).time_le_cost.trans ad
    simp only [OAEPSlotExtraction.strip,pcount,pcount_dropL];rw [Nat.add_mul];omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  calc _ ≤ 500000*(M*X^((e+1)*5))*(KM*((M+4)*X^((e+1)*5))^2) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ ad)
          exact (cost_pM_le (OAEPSlotExtraction.strip k) ⟨lf_dropL ..,trivial⟩ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit _))
       _ = _ := by change _ = _*X^(3*((e+1)*5));rw [Nat.mul_comm 3,pow_mul X ((e+1)*5) 3];exact productCost ..
end Foundations.OAEPCacheAddress
