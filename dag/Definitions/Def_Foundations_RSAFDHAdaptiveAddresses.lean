import Definitions.Def_Foundations_FDHAdaptiveTableSplit
import Definitions.Def_Foundations_RSAFDHMachineGame

/-! # Native RSA-FDH messages inside the full bounded ROM address space
The signing slice has exactly one address per fixed-width message.
Every other public query, including an overlength word, is answered by
the independent complementary table. -/
namespace Foundations.RSAFDHAdaptiveAddresses
open SigabaNeo Cslib ROM FDHWholeOracle FDHAdaptiveTableSplit
variable {h : ROM.Params}

def atWidth (m : ℕ) (a : Row (h:=h)) : Prop := a.1.val=m
instance (m : ℕ) : DecidablePred (atWidth (h:=h) m) := fun _ => inferInstanceAs (Decidable (_=_))

def slice (m : ℕ) (room : m≤h.maxInput) :
    BitString m ≃ {a : Row (h:=h) // atWidth m a} where
  toFun z := ⟨⟨⟨m,by omega⟩,z⟩,rfl⟩
  invFun a := a.property ▸ a.val.2
  left_inv z := rfl
  right_inv := by
    rintro ⟨⟨⟨j,hi⟩,z⟩,eq⟩
    change j=m at eq
    subst j
    rfl

def spare (m : ℕ) (outside : (a : {a : Row (h:=h) // ¬atWidth m a}) → Cell (h:=h)) (x : Word) : Word :=
  if fit : x.length≤h.maxInput then
    if off : x.length≠m then
      List.ofFn (outside ⟨⟨⟨x.length,by omega⟩,PRF.wordFun x.length x⟩,off⟩)
    else []
  else []

theorem merged (m : ℕ) (inside : (a : {a : Row (h:=h) // atWidth m a}) → Cell (h:=h))
    (outside : (a : {a : Row (h:=h) // ¬atWidth m a}) → Cell (h:=h)) (a : Row (h:=h)) :
    merge (atWidth m) inside outside a =
      if ok : a.1.val=m then inside ⟨a,ok⟩ else outside ⟨a,ok⟩ := rfl

theorem publicRead {n : ℕ} [NeZero n] (m L : ℕ) (room : m≤h.maxInput)
    (inside : (a : {a : Row (h:=h) // atWidth m a}) → Cell (h:=h))
    (outside : (a : {a : Row (h:=h) // ¬atWidth m a}) → Cell (h:=h)) (x : Word) :
    (RSAFDHMachineGame.plain (n:=n) m h.outLen L (spare m outside)).hash
      (fun j => inside (slice m room j)) x=read h (merge (atWidth m) inside outside) (true,x) := by
  by_cases eq : x.length=m
  · subst m
    simp [RSAFDHMachineGame.plain,RSAFDHMachineGame.read,FDHWholeOracle.read,room,merged]
    rfl
  · by_cases fit : x.length≤h.maxInput <;>
      simp [RSAFDHMachineGame.plain,RSAFDHMachineGame.read,FDHWholeOracle.read,eq,fit,spare,merged]
theorem independent (m : ℕ) (room : m≤h.maxInput) :
    (Probability.PMF.pi (fun _ : {a : Row (h:=h) // atWidth m a} => Probability.PMF.uniformOfFintype (Cell (h:=h)))).map
      (fun inside j => inside (slice m room j)) =
    Probability.PMF.pi (fun _ : BitString m => Probability.PMF.uniformOfFintype (Cell (h:=h))) := by
  exact Probability.PMF.pi_map_comp_equiv _ _

end Foundations.RSAFDHAdaptiveAddresses
