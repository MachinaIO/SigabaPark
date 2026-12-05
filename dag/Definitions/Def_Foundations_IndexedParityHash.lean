import Definitions.Def_Foundations_IndexedParitySecurity

/-! # Indexed XOR hashing on variable block sequences, with explicit machines
Cancel positions common to the two messages, then run the compiled parity
test on the remaining distinct PRF inputs. -/
namespace Foundations.IndexedParityHash
open SigabaNeo Cslib HashIndexedXor IndexedParityTape IndexedParityLaw

def changed {ι : Type} [DecidableEq ι] (S T : Finset ι) := (S \ T) ∪ (T \ S)

theorem nonempty {ι : Type} [DecidableEq ι] (S T : Finset ι) (ne : S≠T) : (changed S T).Nonempty := by
  by_contra! h
  apply ne
  ext i
  have hno : i ∉ changed S T := by simp [h]
  simpa [changed] using (show i∈S ↔ i∈T by
    by_cases a : i∈S <;> by_cases b : i∈T <;> simp_all [changed])

theorem cancel {ι : Type} [DecidableEq ι] {n : ℕ} (S T : Finset ι) (f : ι → Blk n) :
    (∑ i ∈ S, f i) = ∑ i ∈ T, f i ↔ (∑ i ∈ changed S T, f i) = 0 := by
  have dis : Disjoint (S \ T) (T \ S) := by
    apply Finset.disjoint_left.mpr; intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have decomp (A B : Finset ι) : (∑ i ∈ A \ B, f i) + ∑ i ∈ A ∩ B, f i = ∑ i ∈ A, f i := by
    rw [←Finset.sum_union _,Finset.sdiff_union_inter]
    exact Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2
  rw [← decomp S T,← decomp T S,Finset.inter_comm T S,add_left_inj,changed,Finset.sum_union dis]
  constructor
  · intro eq; rw [eq,BitString.add_self]
  · intro eq
    calc _ = (∑ i ∈ S \ T, f i) + ((∑ i ∈ T \ S, f i)+(∑ i ∈ T \ S, f i)) := by rw [BitString.add_self,add_zero]
         _ = _ := by rw [←add_assoc,eq,zero_add]

noncomputable def schedule {ι : Type} (p : PRF.Params) (e : ι ↪ (Fin p.inLen → Bool))
    (D : Finset ι) : Fin (Fintype.card D) ↪ (Fin p.inLen → Bool) :=
  ((Fintype.equivFin D).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans e

theorem indexed {X : Type} [Fintype X] [DecidableEq X] (p : PRF.Params) (I : Impl PRF.sig)
    (wf : PRF.WellFormed p I) (sec : PRF.Secure p I) (L : ℕ)
    (e : (Fin L × X) ↪ (Fin p.inLen → Bool)) (u v : Fin L → Option X) (ne : u≠v) :
    let S := positions u
    let T := positions v
    let D := changed S T
    let t := Fintype.card D
    let tag := fun k (V : Finset (Fin L × X)) => ∑ i ∈ V, block p I k (e i)
    0<t ∧ t ≤ 2*L ∧
      prob (uniformWord p.keyLen) (fun k => tag k S = tag k T) ≤
        Real.sqrt ((IndexedParitySecurity.cost p t (schedule p e D) : ℝ)/2^p.secBits) + 1/(2:ℝ)^p.outLen := by
  let S := positions u
  let T := positions v
  let D := changed S T
  let t := Fintype.card D
  have hpos : 0<t := by
    simpa [t] using Finset.card_pos.mpr (nonempty S T (fun h => ne (positions_inj h)))
  have hlen : t ≤ 2*L := by
    have ds : (S \ T).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
    have dt : (T \ S).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
    have u := position_count u
    have v := position_count v
    have b := Finset.card_union_le (S \ T) (T \ S)
    change Fintype.card D ≤ _
    rw [Fintype.card_coe]
    change ((S \ T) ∪ (T \ S)).card ≤ _
    change S.card ≤ L at u
    change T.card ≤ L at v
    omega
  refine ⟨hpos,hlen,?_⟩
  have eq (k : List Bool) : (∑ i ∈ S, block p I k (e i)) = (∑ i ∈ T, block p I k (e i)) ↔
      (∑ i, block p I k (schedule p e D i)) = 0 := by
    rw [cancel]
    change (∑ j ∈ D, block p I k (e j)) = 0 ↔ (∑ i, block p I k (e (((Fintype.equivFin D).symm i).val)))=0
    rw [Equiv.sum_comp (Fintype.equivFin D).symm (fun i : D => block p I k (e i.val)),
      Finset.sum_subtype D (fun _ => Iff.rfl)]
  change prob _ (fun k => (∑ i ∈ S, block p I k (e i)) = (∑ i ∈ T, block p I k (e i))) ≤ _
  simp only [eq]
  exact IndexedParitySecurity.bound p I wf sec t hpos (schedule p e D)

end Foundations.IndexedParityHash
