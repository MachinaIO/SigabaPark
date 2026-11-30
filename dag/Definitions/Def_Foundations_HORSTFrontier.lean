import Definitions.Def_Foundations_HORST
import Mathlib.Tactic

/-! # Compact shared authentication proofs for HORST

Boneh–Shoup §14.4.1, p. 594. The public subset fixes the order and shape of
the proof. Exactly one hash is transmitted for each maximal subtree with no
opening. The opening preimages are sent separately. For k = 2^r openings of
a depth-d tree the proof contains at most k (d-r) hash values. -/
namespace Foundations.HORSTFrontier
open HORST
variable {X Y : Type}
abbrev Sel (d : ℕ) := Index d → Bool
def side {d : ℕ} (s : Sel (d+1)) (b : Bool) : Sel d := fun j => s (Fin.cons b j)

def hits : (d : ℕ) → Sel d → ℕ
  | 0,s => if s Fin.elim0 then 1 else 0
  | d+1,s => hits d (side s false) + hits d (side s true)

/-- Number of hash words in the ordered proof. -/
def words : (d : ℕ) → Sel d → ℕ
  | 0,s => if s Fin.elim0 then 0 else 1
  | d+1,s => if hits (d+1) s=0 then 1 else words d (side s false)+words d (side s true)

def Proof (Y : Type) : (d : ℕ) → Sel d → Type
  | 0,s => if s Fin.elim0 then Unit else Y
  | d+1,s => if hits (d+1) s=0 then Y else Proof Y d (side s false) × Proof Y d (side s true)

def make (h : Y × Y → Y) : (d : ℕ) → (s : Sel d) → (Index d → Y) → Proof Y d s
  | 0,s,ys => by
    unfold Proof; split
    · exact ()
    · exact ys Fin.elim0
  | d+1,s,ys => by
    unfold Proof; split
    · exact tree h (d+1) ys
    · exact (make h d (side s false) (fun i => ys (Fin.cons false i)),
             make h d (side s true) (fun i => ys (Fin.cons true i)))

def read (h : Y × Y → Y) : (d : ℕ) → (s : Sel d) → Proof Y d s → (Index d → Y) → Y
  | 0,s,a,ys => by
    unfold Proof at a; split at a
    · exact ys Fin.elim0
    · exact a
  | d+1,s,a,ys => by
    unfold Proof at a; split at a
    · exact a
    · exact h (read h d (side s false) a.1 (fun i => ys (Fin.cons false i)),
               read h d (side s true) a.2 (fun i => ys (Fin.cons true i)))

theorem honest (h : Y × Y → Y) : ∀ d (s : Sel d) (ys : Index d → Y),
    read h d s (make h d s ys) ys = tree h d ys
  | 0,s,ys => by cases hs : s Fin.elim0 <;> simp [read,make,hs,tree]
  | d+1,s,ys => by
    by_cases hs : hits (d+1) s=0
    · simp [read,make,hs]
    · simp [read,make,hs,tree,honest h d]

theorem positive : ∀ d (s : Sel d) (i : Index d), s i=true → 0<hits d s
  | 0,s,i,hi => by
    have he : i=Fin.elim0 := funext (fun j => j.elim0)
    simp [hits,←he,hi]
  | d+1,s,i,hi => by
    have hs : side s (i 0) (Fin.tail i)=true := by simpa [side] using hi
    have hh := positive d _ _ hs
    cases hb : i 0 <;> simp [hb] at hh <;> simp only [hits] <;> omega

/-- A changed selected leaf below the same root yields a compression collision. -/
theorem binding (h : Y × Y → Y) : ∀ d (s : Sel d) (ys zs : Index d → Y)
    (a : Proof Y d s) (i : Index d), s i = true → zs i ≠ ys i →
    read h d s a zs = tree h d ys → ∃ u v, u ≠ v ∧ h u = h v
  | 0,s,ys,zs,a,i,hi,hn,hroot => by
    have he : i=Fin.elim0 := funext (fun j => j.elim0)
    subst i; simp [read,hi,tree,hn] at hroot
  | d+1,s,ys,zs,a,i,hi,hn,hroot => by
    have hne := (positive _ _ i hi).ne'
    let pair : Proof Y d (side s false) × Proof Y d (side s true) :=
      cast (by rw [Proof,if_neg hne]) a
    let x := fun b => tree h d (fun j => ys (Fin.cons b j))
    let u := read h d (side s false) pair.1 (fun j => zs (Fin.cons false j))
    let v := read h d (side s true) pair.2 (fun j => zs (Fin.cons true j))
    have hr : h (u,v) = h (x false,x true) := by simpa [read,hne,tree,u,v,x,pair] using hroot
    by_cases he : (u,v)=(x false,x true)
    · have hs : side s (i 0) (Fin.tail i)=true := by simpa [side] using hi
      cases hb : i 0
      · exact binding h d _ _ _ pair.1 (Fin.tail i) (by simpa [hb] using hs)
          (by simpa [←hb] using hn) (congrArg Prod.fst he)
      · exact binding h d _ _ _ pair.2 (Fin.tail i) (by simpa [hb] using hs)
          (by simpa [←hb] using hn) (congrArg Prod.snd he)
    · exact ⟨_,_,he,hr⟩

private theorem coarse : ∀ d (s : Sel d), words d s + hits d s ≤ 1+d*hits d s
  | 0,s => by cases h : s Fin.elim0 <;> simp [words,hits,h]
  | d+1,s => by
    by_cases h : hits (d+1) s=0
    · simp [words,h]
    · have h₁ := coarse d (side s false)
      have h₂ := coarse d (side s true)
      rw [words,if_neg h,hits,Nat.succ_mul,Nat.mul_add]
      rw [hits] at h
      omega

theorem layers : ∀ d r (s : Sel d), r≤d →
    words d s + hits d s ≤ 2^r+(d-r)*hits d s
  | d,0,s,_ => by simpa using coarse d s
  | 0,r+1,_,hr => by omega
  | d+1,r+1,s,hr => by
    by_cases h : hits (d+1) s=0
    · simp [words,h]; exact Nat.one_le_two_pow
    · have h₁ := layers d r (side s false) (by omega)
      have h₂ := layers d r (side s true) (by omega)
      rw [words,if_neg h,hits,pow_succ,Nat.succ_sub_succ,Nat.mul_add]
      omega

theorem size (d r : ℕ) (s : Sel d) (hr : r≤d) (hk : hits d s=2^r) :
    words d s ≤ (d-r)*hits d s := by
  have hh := layers d r s hr
  rw [← hk] at hh
  omega

theorem hit_sum : ∀ d (s : Sel d), hits d s = ∑ i, (if s i then 1 else 0 : ℕ)
  | 0,s => by
    rw [Fintype.sum_subsingleton _ Fin.elim0]; rfl
  | d+1,s => by
    rw [hits,hit_sum d,hit_sum d,← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp]
    simp [Fintype.sum_prod_type,Fintype.sum_bool,side,Fin.consEquiv_apply,Nat.add_comm] <;> rfl

def selection {d : ℕ} (P : Finset (Index d)) : Sel d := fun i => decide (i∈P)

theorem hits_card {d : ℕ} (P : Finset (Index d)) : hits d (selection P)=P.card := by
  classical
  rw [hit_sum]; simp [selection,← Finset.sum_filter]

def pack : (d : ℕ) → (s : Sel d) → Proof Y d s → List Y
  | 0,s,a => by unfold Proof at a; split at a
                · exact []
                · exact [a]
  | d+1,s,a => by unfold Proof at a; split at a
                  · exact [a]
                  · exact pack d (side s false) a.1 ++ pack d (side s true) a.2

theorem packed : ∀ d (s : Sel d) (a : Proof Y d s), (pack d s a).length = words d s
  | 0,s,a => by cases h : s Fin.elim0 <;> simp [pack,words,h]
  | d+1,s,a => by by_cases h : hits (d+1) s=0 <;> simp [pack,words,h,packed d]

def leaves {d : ℕ} (P : Finset (Index d)) (f : X → Y) (fallback : Y)
    (openings : (i : P) → X) (j : Index d) := if h : j∈P then f (openings ⟨j,h⟩) else fallback

theorem read_agrees (h : Y × Y → Y) : ∀ d (s : Sel d) (a : Proof Y d s) (xs ys : Index d → Y),
    (∀ i, s i=true → xs i=ys i) → read h d s a xs=read h d s a ys
  | 0,s,a,xs,ys,he => by cases hs : s Fin.elim0 <;> simp [read,hs] <;> exact he _ hs
  | d+1,s,a,xs,ys,he => by
      by_cases hz : hits (d+1) s=0
      · simp [read,hz]
      · simp only [read,hz,↓reduceDIte]
        congr 2 <;> apply read_agrees h d <;> exact fun i hi => he _ hi

theorem correct {d : ℕ} (P : Finset (Index d)) (h : Y × Y → Y) (f : X → Y) (sk : Index d → X)
    (fallback : Y) :
    read h d (selection P) (make h d (selection P) (f ∘ sk)) (leaves P f fallback (fun i => sk i)) =
    tree h d (f ∘ sk) := by
  rw [← honest h d (selection P) (f ∘ sk)]
  apply read_agrees
  intro i hi
  have hh : i∈P := of_decide_eq_true hi
  simp [leaves,hh]

theorem extract {M : Type} {d : ℕ} (P : M → Finset (Index d)) (h : Y × Y → Y)
    (f : X → Y) (pk : Index d → Y) (k : ℕ) (hw : ∀ m, (P m).card=k)
    (hinj : Function.Injective P) (m m' : M) (hm : m'≠m) (openings : (i : P m') → X)
    (a : Proof Y d (selection (P m'))) (fallback : Y)
    (ha : read h d (selection (P m')) a (leaves (P m') f fallback openings) = tree h d pk) :
    (∃ i : P m', (i : Index d)∉P m ∧ f (openings i)=pk i) ∨ (∃ u v, u≠v ∧ h u=h v) := by
  obtain ⟨i,hi⟩ := HORST.new_index P k hw hinj hm
  by_cases hh : f (openings i)=pk i
  · exact Or.inl ⟨i,hi,hh⟩
  · exact Or.inr (binding h d _ _ _ a i (by simp [selection]) (by simpa [leaves] using hh) ha)

end Foundations.HORSTFrontier
