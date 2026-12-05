import Definitions.Def_Foundations_PKEHeaderResources
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! Combined cost of the actual four-channel CCA reduction. -/
set_option maxHeartbeats 2000000
namespace Foundations.PKE.HeaderBudget
open SigabaNeo Cslib MRoutine EtMR MerkleBounds HeaderDriver
structure Args where
  p : Params
  src : Params
  I : Impl sig
  D : ℕ
  single : Bool
  A : Machine 2

def width (i : Args) := HybridRelay.viewCap i.p i.I+HybridRelay.viewCap i.src i.I+
  cost i.I+i.D+i.A.cost

private abbrev T (i : Args) := i.A.time
private noncomputable abbrev Q (i : Args) := (base i.p i.src i.I i.A).time
private abbrev C (i : Args) := cost i.I+1

local infixl:65 " +ₚ " => MerkleBounds.Poly.add
local infixl:70 " *ₚ " => MerkleBounds.Poly.mul

private theorem caps_poly {ι : Type} {z D T C Q W : ι → ℕ}
    (hd : Poly z D) (ht : Poly z T) (hc : Poly z C) (hq : Poly z Q) (hw : Poly z W) :
    (Poly z fun i => encBudget (D i) (T i) (C i) (Q i)) ∧
    (Poly z fun i => decBudget (D i) (T i) (C i) (Q i)) ∧
    (Poly z fun i => fetchBudget (W i) (storeCap (D i) (T i) (C i) (Q i))) ∧
    (Poly z fun i => setupBudget (D i) (T i) (C i) (Q i)) := by
  have store := const 2 *ₚ (const 1 +ₚ ht *ₚ (const 2 *ₚ (const 2 *ₚ hc +ₚ const 2 *ₚ hd +ₚ const 2) +ₚ const 1))
    +ₚ const 2 *ₚ (ht *ₚ (const 2 *ₚ hc +ₚ const 1)) +ₚ const 2 *ₚ hq +ₚ const 3
  have guard := const 25 *ₚ store +ₚ ht *ₚ (const 8 *ₚ hc +ₚ const 20)
    +ₚ const 5 *ₚ ((hq +ₚ const 1) *ₚ (const 4 *ₚ hq +ₚ const 2 *ₚ hd +ₚ const 3))
    +ₚ const 9 *ₚ (hq +ₚ const 1) +ₚ const 110
  have buffer := store +ₚ const 20 *ₚ hq +ₚ const 3 *ₚ hd +ₚ const 2 *ₚ hc +ₚ const 20
  have take := const 2 *ₚ hq +ₚ const 4 +ₚ (hq +ₚ const 1) +ₚ const 6
  have query := const 4 *ₚ buffer +ₚ const 2 *ₚ hc +ₚ const 6 +ₚ hc +ₚ const 6
  have clock {a b : ι → ℕ} (ha : Poly z a) (hb : Poly z b) : Poly z (fun i => clockBound (a i) (b i)) :=
    ha *ₚ (const 2 *ₚ (hb +ₚ ha) +ₚ const 5)
  have routine {a v : ι → ℕ} (ha : Poly z a) (hv : Poly z v) : Poly z (fun i => routBound (Q i)
      (HeaderEncCall.capacity (storeCap (D i) (T i) (C i) (Q i)) (Q i) (D i) (C i)) (C i) (a i) (v i)) :=
    const 2 *ₚ hq +ₚ const 24 +ₚ const 60 *ₚ ha +ₚ const 60 *ₚ hv +ₚ take
      +ₚ clock ha buffer +ₚ query +ₚ clock hv buffer +ₚ const 2
  have encryptPrep := guard +ₚ const 150 *ₚ hq +ₚ hc +ₚ const 200
  have encryptPost := const 60 *ₚ store +ₚ const 24 *ₚ hc +ₚ const 18 *ₚ hd +ₚ const 150
  have decryptPrep := guard +ₚ const 25 *ₚ store +ₚ const 35 *ₚ hq +ₚ hc
    +ₚ const 2 *ₚ (ht *ₚ (const 8 *ₚ (const 2 *ₚ hc +ₚ const 2 *ₚ hd +ₚ const 3) +ₚ const 8) +ₚ const 4) +ₚ const 360
  have decryptPost := const 5 *ₚ ((hc +ₚ const 1) *ₚ hc) +ₚ const 9 *ₚ (hc +ₚ const 1) +ₚ const 2 *ₚ hd +ₚ const 100
  have fetch := const 42 *ₚ store +ₚ const 2 *ₚ hw +ₚ const 100
  have setup := const 31 *ₚ (hq +ₚ const 2) +ₚ const 70
  exact ⟨routine encryptPrep encryptPost,routine decryptPrep decryptPost,
    const 60 *ₚ fetch +ₚ const 2 +ₚ clock fetch store,
    const 2 *ₚ hq +ₚ const 10 +ₚ const 60 *ₚ setup +ₚ take +ₚ clock setup (store +ₚ hq +ₚ const 1)⟩

theorem cost_poly : Poly width (fun i => (reduce i.p i.src i.I i.D i.single i.A).cost) := by
  have ha : Poly width (fun i => i.A.cost) := linear fun i => by unfold width;omega
  have ht : Poly width T := ha.of_le fun i => by unfold T Machine.cost;omega
  have hd : Poly width Args.D := linear fun i => by unfold width;omega
  have hc : Poly width C := linear fun i => by unfold C width;omega
  have hw : Poly width (fun i => (paramsWord i.p).length) := linear fun i => by unfold width HybridRelay.viewCap;omega
  obtain ⟨k,d,hdriver⟩ := HeaderDriver.cost_uniform
  have hx : Poly width (fun i => HybridRelay.viewCap i.src i.I+HybridRelay.viewCap i.p i.I+i.A.cost+1) :=
    linear fun i => by unfold width;omega
  have hbase : Poly width (fun i => (base i.p i.src i.I i.A).cost) := ((const k).mul (hx.pow d)).of_le (fun i => hdriver (HybridRelay.viewCap i.src i.I) (HybridRelay.viewCap i.p i.I) i.A)
  have hq : Poly width Q := hbase.of_le fun i => by exact Nat.le_add_right _ _
  let N := fun i => storeCap i.D (T i) (C i) (Q i)
  let E := fun i => encBudget i.D (T i) (C i) (Q i)
  let F := fun i => decBudget i.D (T i) (C i) (Q i)
  let G := fun i => fetchBudget (paramsWord i.p).length (N i)
  let J := fun i => setupBudget i.D (T i) (C i) (Q i)
  obtain ⟨he,hf,hg,hj⟩ := caps_poly hd ht hc hq hw
  let H := fun i => family i.p i.D (T i) (C i) (Q i) i.single
  let L := fun i => replyCap i.p (Q i) (C i)
  have hl : Poly width L := ((((hc.add (const 1)).add ((const 2).mul hw)).add ((const 2).mul hq)).add (const 2))
  let Y := fun i => E i+F i+G i+J i+L i+1
  have hy : Poly width Y := ((((he.add hf).add hg).add hj).add hl).add (const 1)
  let α := 3^(42+mTapes (HashSignS.padM 0))+(stateWord ([],[])).length+1
  apply (((const (HashSignS.factK 4 2 α)).mul (hy.pow 20)).mul hbase).of_le
  intro i
  let n := ∑ o, (H i o).time
  let a := ∑ o, Fintype.card (H i o).State
  have hres : a+n≤E i+F i+G i+J i := by
    dsimp only [a,n]
    rw [← Finset.sum_add_distrib]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero]
    have h1 := enc_resource (HashSignS.padM 0) i.p i.D (T i) (C i) (Q i) i.single
    have h2 := dec_resource (HashSignS.padM 0) i.p i.D (T i) (C i) (Q i) i.single
    have h3 := fetch_resource (HashSignS.padM 0) i.p (N i)
    have h4 := setup_resource (HashSignS.padM 0) i.D (T i) (C i) (Q i)
    change _+(_+(_+_))≤_
    exact (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 h4))).trans_eq (by dsimp [E,F,G,J];omega)
  have y1 : 1≤Y i := by dsimp [Y];omega
  have hα : 0<α := Nat.zero_lt_succ _
  have hinit : (stateWord ([],[])).length≤α := Nat.le_succ_of_le (Nat.le_add_left _ _)
  have hpow : 3^(42+mTapes (HashSignS.padM 0))≤α := Nat.le_succ_of_le (Nat.le_add_right _ _)
  have y4 : Y i≤α*(Y i)^4 := (by simpa using Nat.pow_le_pow_right y1 (by decide : 1≤4) : Y i≤(Y i)^4) |>.trans (Nat.le_mul_of_pos_left _ hα)
  have fac := HashSignS.factor_gen (H i) n (L i) (stateWord ([],[])).length α (Y i) y1
    (by apply le_trans _ y4;change a≤_;dsimp [Y];omega)
    (by apply le_trans _ y4;dsimp [Y];omega)
    (by apply le_trans _ y4;dsimp [Y];omega)
    hinit (hpow.trans (Nat.le_mul_of_pos_right α (by positivity)))
  exact (InlineFwd.cost_fwdMachine_le (H i) (base i.p i.src i.I i.A) _ n (L i)).trans (Nat.mul_le_mul_right _ fac)

theorem uniform : ∃ K e : ℕ,∀ (p src : Params) (I : Impl sig) (D : ℕ) (single : Bool) (A : Machine 2),
    (reduce p src I D single A).cost ≤ K*(HybridRelay.viewCap p I+HybridRelay.viewCap src I+cost I+D+A.cost+1)^e ∧
    (HeaderRelay.Domain p src D → Correct src I → ∀ b,
      outputsOne (ccaExp src I single b (reduce p src I D single A))=outputsOne (HeaderExperiment.game p src I D single b A)) := by
  obtain ⟨K,e,h⟩ := cost_poly
  exact ⟨K,e,fun p src I D single A => ⟨h ⟨p,src,I,D,single,A⟩,fun hd hc b => reduction_exact p src I D single b A hd hc⟩⟩

theorem security : ∃ K e : ℕ,∀ (p src : Params) (I : Impl sig) (D : ℕ) (A : Machine 2)
    (single : Bool), HeaderRelay.Domain p src D → Correct src I →
    (if single then OneCCASecure src I else CCASecure src I) →
    IndistBits src.secBits (K*(HybridRelay.viewCap p I+HybridRelay.viewCap src I+cost I+D+A.cost+1)^e)
      (outputsOne (HeaderExperiment.game p src I D single false A))
      (outputsOne (HeaderExperiment.game p src I D single true A)) := by
  obtain ⟨K,e,proof⟩ := uniform
  refine ⟨K,e,?_⟩
  intro p src I D A single hd hc hs
  obtain ⟨costBound,eq⟩ := proof p src I D single A
  rw [← eq hd hc false,← eq hd hc true]
  have h : IndistBits src.secBits (reduce p src I D single A).cost
      (outputsOne (ccaExp src I single false (reduce p src I D single A)))
      (outputsOne (ccaExp src I single true (reduce p src I D single A))) := by
    cases single <;> exact hs _
  exact h.trans (by exact_mod_cast costBound)

end Foundations.PKE.HeaderBudget
