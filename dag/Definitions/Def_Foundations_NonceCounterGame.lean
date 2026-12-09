import Definitions.Def_Foundations_FreshNonceHybrid

namespace Foundations.NonceCounterSchedule.Game
open Cslib SigabaNeo Probability.PMF PRFOutputBlocks FreshNonceHybrid

def rows (V L m : ℕ) : (Fin (V*L) → BitString m) ≃ (Fin V → BitString (L*m)) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)).trans
    (Equiv.piCongrRight fun _ => flattenEquiv L m)

def addresses (n V L : ℕ) (hn : V*L ≤ 2^n) := schedule n V V L hn (Function.Embedding.refl _)

def table (n V L m : ℕ) (hn : V*L ≤ 2^n) (f : PRF.Funs n m) :=
  rows V L m (fun j => f (addresses n V L hn j))

theorem row_law (n V L m : ℕ) (hn : V*L ≤ 2^n) :
    (uniformOfFintype (PRF.Funs n m)).map (table n V L m hn) =
      uniformOfFintype (Fin V → BitString (L*m)) := by
  have h : (uniformOfFintype (PRF.Funs n m)).map (fun f j => f (addresses n V L hn j)) =
      uniformOfFintype (Fin (V*L) → BitString m) :=
    uniformOfFintype_pi_map_comp_embedding _
  rw [← uniformOfFintype_map_equiv (rows V L m),← h,PMF.map_comp]
  rfl

noncomputable def parse (p : NonceCipher.Params) (b : Bool) (q : Query) :
    Option (Fin (2^p.nonceLen) × List Bool) := do
  let some [x,y,v] := decodeArgs 3 q.2 | none
  if NonceCipher.IsMsg p x ∧ NonceCipher.IsMsg p y ∧ x.length = y.length ∧ v.length = p.nonceLen then
    return (BitString.equivFin p.nonceLen (PRF.wordFun p.nonceLen v),if b then y else x)
  else none

noncomputable def pad {l : ℕ} (r : BitString l) (m : List Bool) := PMF.pure (OTP.xorWord m (PRF.funWord r))

noncomputable def ideal (p : NonceCipher.Params) (n L m : ℕ) (hn : 2^p.nonceLen*L ≤ 2^n)
    (b : Bool) (A : Machine 1) :=
  (uniformOfFintype (PRF.Funs n m)).bind fun f => A.runWith
    (handler (parse p b) (fun i => pad (table n _ L m hn f i))) (NonceCipher.paramsWord p) []

theorem pad_uniform (l : ℕ) (m : List Bool) (hm : m.length ≤ l) :
    (uniformOfFintype (BitString l)).bind (fun r => pad r m) = uniformWord m.length := by
  have h := StreamCipher.uniformWord_bind_xorWord l m hm
  simpa only [uniformWord,BitString.uniformList,PMF.bind_map,pad,PRF.funWord,Function.comp_def,BitString] using h

theorem fresh_equal (p : NonceCipher.Params) (l : ℕ) (hm : ∀ m, NonceCipher.IsMsg p m → m.length ≤ l) :
    handler (parse p false) (fun _ x => (uniformOfFintype (BitString l)).bind (fun r => pad r x)) =
    handler (parse p true) (fun _ x => (uniformOfFintype (BitString l)).bind (fun r => pad r x)) := by
  funext q used
  rcases h : decodeArgs 3 q.2 with _ | ⟨_ | ⟨x,_ | ⟨y,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩⟩⟩ <;>
    simp only [handler,parse,h,Option.pure_def,Bool.false_eq_true,ite_false,ite_true] <;> try rfl
  by_cases hv : NonceCipher.IsMsg p x ∧ NonceCipher.IsMsg p y ∧ x.length = y.length ∧ v.length = p.nonceLen
  · simp [hv,pad_uniform l x (hm _ hv.1),pad_uniform l y (hm _ hv.2.1),hv.2.2.1]
  · simp [hv]

theorem ideal_equal (p : NonceCipher.Params) (n L m : ℕ) (hn : 2^p.nonceLen*L ≤ 2^n)
    (hm : ∀ x, NonceCipher.IsMsg p x → x.length ≤ L*m) (A : Machine 1) :
    ideal p n L m hn false A = ideal p n L m hn true A := by
  let P := A.machine.runOracle A.time (NonceCipher.paramsWord p)
  let D := fun _ : Fin (2^p.nonceLen) => uniformOfFintype (BitString (L*m))
  have step (b : Bool) : ideal p n L m hn b A = ProbOracleComp.runWith
      (handler (parse p b) (fun i x => (D i).bind fun r => pad r x)) P [] := by
    rw [← FreshNonceHybrid.empty D]
    rw [pi_uniformOfFintype,← row_law n _ L m hn,PMF.bind_map]
    rfl
  rw [step,step]
  exact congrArg (fun O => ProbOracleComp.runWith O P []) (fresh_equal p (L*m) hm)

end Foundations.NonceCounterSchedule.Game
