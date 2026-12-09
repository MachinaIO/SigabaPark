import Definitions.Def_Foundations_CMACSeededCBC

/-! Single-key CMAC on fixed-length full-block vectors with a nonzero first block.
The distinguisher can vary every message block adaptively. -/
namespace Foundations.CMACMultiblock
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion
abbrev Msg (n L : ℕ) := {q : Fin (L+2) → Block n // q 0≠0}
def seed (n L : ℕ) : CBCInput n (L+2) := ⟨0,fun _ => 0⟩
def blocks {n L : ℕ} (s : Block n) (q : Msg n L) (i : Fin (L+2)) :=
  if i=Fin.last (L+1) then q.val i+s else q.val i
def encode {n L : ℕ} (s : Block n) : Msg n L ↪ CBCInput n (L+2) where
  toFun q := ⟨Fin.last (L+1),blocks s q⟩
  inj' := by
    intro a b h
    have he := (Sigma.mk.inj_iff.mp h).2
    have eq : blocks s a=blocks s b := eq_of_heq he
    apply Subtype.ext;funext i
    have hi := congrFun eq i
    by_cases last : i=Fin.last (L+1) <;> simpa [blocks,last] using hi

theorem distinct {n L : ℕ} (s : Block n) (q : Msg n L) : encode s q≠seed n L := by
  intro h
  have e := congrArg (fun z : CBCInput n (L+2) => z.1.val) h
  change L+1=0 at e;omega

theorem safe {n L : ℕ} (s : Block n) (xs : List (Msg n L)) :
    CBCPrefixFree (seed n L::xs.map (encode s)) := by
  intro x hx y hy ne pre
  rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with rfl|hy
  · exact ne rfl
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨tail,eq⟩ := pre
    have ev : cbcInputBlocks ((encode s) v)=List.ofFn (blocks s v) := rfl
    rw [ev] at eq
    have head := congrArg List.head? eq
    have nz : (0 : Fin (L+2))≠Fin.last (L+1) := by intro h;have := congrArg Fin.val h;change 0=L+1 at this;omega
    apply v.property
    have he : (0 : Block n)=blocks s v 0 := by simpa [seed,cbcInputBlocks,List.ofFn_succ] using head
    simpa [blocks,nz] using he.symm
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    have sz := pre.length_le
    simp only [length_cbcInputBlocks] at sz
    change L+2≤1 at sz;omega
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
    have eq := pre.sublist.eq_of_length (by simp only [length_cbcInputBlocks];rfl)
    apply ne
    have h : blocks s v=blocks s u := List.ofFn_inj.mp eq
    exact congrArg (fun b : Fin (L+2) → Block n => (⟨Fin.last (L+1),b⟩ : CBCInput n (L+2))) h

def tag {n L : ℕ} (r : List Bool) (g : Block n → Block n) (q : Msg n L) :=
  cbcMacBlocks g 0 (List.ofFn (blocks (CMACMaskPermutation.mask r (g 0)) q))

theorem smooth {n L : ℕ} (r : List Bool) (a : Tree (Msg n L) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (Msg n L → Block n)
    |prob (U.map (fun g => (transcript (tag r g) a).1)) (·=true)-
      prob (R.map (fun f => (transcript f a).1)) (·=true)|≤
      ((Q+1:ℕ):ℝ)^2*((L+2:ℕ):ℝ)^2/(2*2^n) := by
  let e := fun s : Block n => encode (L:=L) (CMACMaskPermutation.mask r s)
  have h := CMACSeededCBC.smooth (seed n L) e (fun s q => distinct _ q) a Q limit (fun g => safe _ _)
  have init (g : Block n → Block n) : cbcMacFinite g (seed n L)=g 0 := by
    simp [cbcMacFinite,seed,cbcInputBlocks,List.ofFn_succ,cbcMacBlocks_cons,cbcMacBlocks_nil]
  dsimp only at h
  simp only [PMF.map_comp,Function.comp_def,init] at h
  exact h
end Foundations.CMACMultiblock
