import Definitions.Def_Foundations_MerkleDamgard_LoopCost
import Definitions.Def_Foundations_HashSign_Uniform

/-! # Uniform cost certificates for families of Merkle tape programs

A certificate controls the compiled state count as well as the clock and tape
length coefficients. Composition preserves polynomial dependence on the public
parameters. The input tape bound remains the independent argument of P2.
-/
namespace Foundations.MerkleBounds
open SigabaNeo SigabaNeo.Tape MerkleDamgard.MDL HashSignU

variable {ι : Type} {z : ι → ℕ}
def Poly (z f : ι → ℕ) := ∃ K D : ℕ, ∀ i, f i ≤ K*(z i+1)^D

theorem const (n : ℕ) : Poly z (fun _ => n) := ⟨n,0,fun _ => by simp⟩

theorem linear {f : ι → ℕ} (h : ∀ i, f i ≤ z i+1) : Poly z f :=
  ⟨1,1,fun i => by simpa using h i⟩

theorem Poly.of_le {f g : ι → ℕ} (h : Poly z g) (hh : ∀ i, f i ≤ g i) : Poly z f := by
  obtain ⟨K,D,h⟩ := h
  exact ⟨K,D,fun i => (hh i).trans (h i)⟩

theorem Poly.add {f g : ι → ℕ} (h : Poly z f) (j : Poly z g) : Poly z (fun i => f i+g i) := by
  obtain ⟨K,D,h⟩ := h; obtain ⟨L,E,j⟩ := j
  exact ⟨_,_,fun i => pb_add (by omega) (h i) (j i)⟩

theorem Poly.mul {f g : ι → ℕ} (h : Poly z f) (j : Poly z g) : Poly z (fun i => f i*g i) := by
  obtain ⟨K,D,h⟩ := h; obtain ⟨L,E,j⟩ := j
  exact ⟨_,_,fun i => pb_mul (h i) (j i)⟩

theorem Poly.pow {f : ι → ℕ} (h : Poly z f) (n : ℕ) : Poly z (fun i => f i^n) := by
  obtain ⟨K,D,h⟩ := h
  exact ⟨_,_,fun i => pb_pow n (h i)⟩

def Cert (z : ι → ℕ) (p : ι → XProg 17) :=
  ∃ a b : ι → ℕ, Poly z a ∧ Poly z b ∧ Poly z (fun i => (p i).size) ∧ ∀ i, P2 (p i) (a i) (b i)

theorem fixed {p : XProg 17} {a b : ℕ} (h : P2 p a b) : Cert z (fun _ => p) :=
  ⟨_,_,const a,const b,const p.size,fun _ => h⟩

theorem Cert.seq {p q : ι → XProg 17} (hp : Cert z p) (hq : Cert z q) :
    Cert z (fun i => .seq (p i) (q i)) := by
  obtain ⟨a,b,ha,hb,hs,h⟩ := hp; obtain ⟨c,d,hc,hd,ht,j⟩ := hq
  exact ⟨_,_,ha.add (hc.mul ((hb.add (const 1)).pow 2)),hd.mul (hb.add (const 1)),
    hs.add ht,fun i => (h i).seq (j i)⟩

theorem Cert.blank {p q : ι → XProg 17} (t : Fin 17) (hp : Cert z p) (hq : Cert z q) :
    Cert z (fun i => .ifBlank t (p i) (q i)) := by
  obtain ⟨a,b,ha,hb,hs,h⟩ := hp; obtain ⟨c,d,hc,hd,ht,j⟩ := hq
  exact ⟨_,_,(ha.add hc).add (const 1),hb.add hd,(hs.add ht).add (const 1),
    fun i => P2.ifBlank (h i) (j i)⟩

theorem Cert.bit {p q : ι → XProg 17} (t : Fin 17) (hp : Cert z p) (hq : Cert z q) :
    Cert z (fun i => .ifBit t (p i) (q i)) := by
  obtain ⟨a,b,ha,hb,hs,h⟩ := hp; obtain ⟨c,d,hc,hd,ht,j⟩ := hq
  exact ⟨_,_,(ha.add hc).add (const 1),hb.add hd,(hs.add ht).add (const 1),
    fun i => P2.ifBit (h i) (j i)⟩

theorem size17 : ∀ (p : Prog 17), p.LoopFree → p.size ≤ 60 * p.pcount
  | .prim a, _ => by cases a <;> simp [Prog.size,Prog.pcount,Prim.pad]
  | .coin _, _ => by simp [Prog.size,Prog.pcount]
  | .seq p q, h => by
    have := size17 p h.1; have := size17 q h.2; simp only [Prog.size,Prog.pcount]; omega
  | .ifBlank _ p q, h => by
    have := size17 p h.1; have := size17 q h.2; simp only [Prog.size,Prog.pcount]; omega
  | .ifBit _ p q, h => by
    have := size17 p h.1; have := size17 q h.2; simp only [Prog.size,Prog.pcount]; omega
  | .loop _ _, h => h.elim

theorem leaf {p : ι → Prog 17} (h : ∀ i, (p i).LoopFree)
    (hc : Poly z (fun i => (p i).pcount)) : Cert z (fun i => .prog (p i)) :=
  ⟨_,_,hc.mul (((const 2).mul hc).add (const 5)),hc.add (const 1),
    ((const 60).mul hc).of_le (fun i => size17 _ (h i)),fun i => p2_loopFree _ (h i)⟩

end Foundations.MerkleBounds
