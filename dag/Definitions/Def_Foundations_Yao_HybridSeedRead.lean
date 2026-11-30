import Definitions.Def_Foundations_Yao_OneShotSeed

/-! Fixed-offset reads in the ideal part of the one-shot seed.  Points with
identical gate identifiers address the same word on each wire. -/
namespace Foundations.Yao.HybridSeedRead
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling OneShotSeed HybridCoins GlueP GGMHM

def offset {p : Params} {ι : ℕ} (κ : ℕ) (w : Fin (nW p)) (y : ↥(points p.gates ι)) :=
  coinCount p κ + (κ+1)*((slot y).val+(8*p.gates)*w.val)

theorem address_eq {p : Params} {ι κ : ℕ} (w : Fin (nW p)) (y : ↥(points p.gates ι))
    (t : Fin (κ+1)) : coinCount p κ + (address p ι κ ((w,y),t)).val = offset κ w y+t.val := by
  change coinCount p κ + (t.val+(κ+1)*((slot y).val + (8*p.gates)*w.val)) = _
  unfold offset
  ac_rfl

theorem offset_bound {p : Params} {ι : ℕ} (κ : ℕ) (w : Fin (nW p)) (y : ↥(points p.gates ι)) :
    offset κ w y + (κ+1) ≤ count p κ := by
  let t : Fin (κ+1) := ⟨κ,by omega⟩
  have h := (address p ι κ ((w,y),t)).isLt
  have h' := address_eq w y t
  unfold count
  dsimp only [t] at h'
  omega

theorem honest {p : Params} (ι κ : ℕ) (seed : List Bool) :
    (decode p ι κ seed).1 = readCoins p κ (seed.take (coinCount p κ)) := by
  apply congrArg (coinEquiv p κ)
  funext t
  change seed.getD t.val false = (seed.take _).getD t.val false
  simp [List.getD,List.getElem?_take_of_lt t.isLt]

theorem ideal {p : Params} {ι : ℕ} (κ : ℕ) (w : Fin (nW p)) (y : ↥(points p.gates ι))
    (seed : List Bool) (hs : seed.length = count p κ) :
    PRF.funWord ((decode p ι κ seed).2 (w,y)) = (seed.drop (offset κ w y)).take (κ+1) := by
  have h := offset_bound κ w y
  apply List.ext_getElem
  · simp [PRF.funWord_length,List.length_take,List.length_drop,hs];omega
  · intro i hi hj
    have hi' : i < κ+1 := by simpa [PRF.funWord_length] using hi
    let t : Fin (κ+1) := ⟨i,hi'⟩
    change (List.ofFn ((decode p ι κ seed).2 (w,y)))[i] = _
    apply (List.getElem_ofFn (f := (decode p ι κ seed).2 (w,y)) hi).trans
    change seed.getD (coinCount p κ+(address p ι κ ((w,y),t)).val) false = _
    rw [address_eq]
    have he : offset κ w y + t.val < seed.length := by dsimp only [t];omega
    simp [List.getD,List.getElem?_eq_getElem he,t,List.getElem_take,List.getElem_drop]

def read (start len : ℕ) : Prog 42 := dropL 0 start ⨾ mvL 41 0 len
noncomputable def machine (start len T : ℕ) := pM (read start len) T

theorem lf (start len : ℕ) : (read start len).LoopFree := ⟨lf_dropL ..,lf_mvL ..⟩
theorem cf (start len : ℕ) : (read start len).CoinFree := by
  have a := cf_dropL (0 : Fin 42) start
  have b := cf_mvL (41 : Fin 42) 0 len
  exact Bool.and_eq_true_iff.mpr ⟨a,b⟩

theorem run_machine {p : Params} {ι : ℕ} (κ : ℕ) (w : Fin (nW p)) (y : ↥(points p.gates ι))
    (seed : List Bool) (hs : seed.length = count p κ) :
    (machine (offset κ w y) (κ+1) (count p κ)).run seed =
      PMF.pure (PRF.funWord ((decode p ι κ seed).2 (w,y))) := by
  rw [ideal _ _ _ _ hs,machine,run_pM _ (lf ..) (cf ..) _ _ hs.le,read,run_seq,run_dropL,
    run_mvL (by decide : (41 : Fin 42) ≠ 0)]
  simp [inputStore]

theorem cost_machine (start len T : ℕ) : (machine start len T).cost ≤ KM*(T+(start+1)+(2*len+1)+1)^2 := by
  simpa [machine,read,pcount,pcount_dropL,pcount_mvL,Nat.add_assoc] using cost_pM_le _ (lf start len) T

end Foundations.Yao.HybridSeedRead
