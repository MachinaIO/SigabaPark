import Definitions.Def_Foundations_MachineLoop
import Definitions.Def_Foundations_GlueP_Bounded
import Definitions.Def_Foundations_IteratePassword

/-! Boneh–Shoup Theorem 18.5, p. 738. Given the current verification key, reconstruct the ordered transcript used by the adaptive stopping game. The loop retains one copy of the hash machine independent of the number of previous authentications. All lengths include tuple framing. -/
namespace Foundations.HashHistory
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM GlueP GGMHM ElGamalM
abbrev Word := List Bool
def fLen (w : ℕ) := 2*w+1
def cap (w q : ℕ) := (q+2)*fLen w

def startP (w : ℕ) : Prog 42 := .prim (.copy 1 0) ⨾ frmN 41 1 w ⨾ frmN 41 0 w
def addP (w : ℕ) : Prog 42 := .prim (.copy 41 0) ⨾ mvL 41 0 (fLen w)
def endP (w : ℕ) : Prog 42 := dropL 0 (fLen w) ⨾ .prim (.copy 41 0)
private theorem cf {p r : Prog 42} (hp : p.CoinFree) (hr : r.CoinFree) : (p ⨾ r).CoinFree := by
  change p.coinFreeB && r.coinFreeB = true
  simp only [CoinFree] at hp hr
  simp [hp,hr]
theorem sf (w : ℕ) : (startP w).LoopFree ∧ (startP w).CoinFree :=
  ⟨⟨trivial,lf_frmN ..,lf_frmN ..⟩, cf rfl (cf (cf_frmN ..) (cf_frmN ..))⟩
theorem af (w : ℕ) : (addP w).LoopFree ∧ (addP w).CoinFree :=
  ⟨⟨trivial,lf_mvL ..⟩,cf rfl (cf_mvL ..)⟩
theorem ef (w : ℕ) : (endP w).LoopFree ∧ (endP w).CoinFree :=
  ⟨⟨lf_dropL ..,trivial⟩,cf (cf_dropL ..) rfl⟩
noncomputable def startM (w : ℕ) := boundedM (startP w) w
noncomputable def addM (w q : ℕ) := boundedM (addP w) (cap w q)
noncomputable def endM (w q : ℕ) := boundedM (endP w) (cap w q)
noncomputable def machine (M : Machine) (w q : ℕ) :=
  (startM w).andThenLin (MLoop.loopMachine M (addM w q) (endM w q) (cap w 0) q)

theorem start_run (w : ℕ) (y : Word) (hw : y.length=w) :
    (startM w).run y = PMF.pure (frame y ++ frame y) := by
  rw [startM,run_boundedM _ (sf w).1 (sf w).2,List.take_of_length_le (by omega)]
  simp [startP,run_seq,run_prim,Prim.apply,run_frmN (show (41:Fin 42)≠1 by decide),
    run_frmN (show (41:Fin 42)≠0 by decide),inputStore,hw]

theorem add_run (w q : ℕ) (y tail : Word) (hw : y.length=w) (hl : (frame y ++ tail).length ≤ cap w q) :
    (addM w q).run (frame y ++ tail) = PMF.pure (frame y ++ tail ++ frame y) := by
  have hf : (frame y).length = fLen w := by simp [hw,fLen]
  rw [addM,run_boundedM _ (af w).1 (af w).2,List.take_of_length_le (by omega)]
  simp [addP,run_seq,run_prim,Prim.apply,run_mvL (show (41:Fin 42)≠0 by decide),inputStore,←hf]
theorem end_run (w q : ℕ) (y tail : Word) (hw : y.length=w) (hl : (frame y ++ tail).length ≤ cap w q) :
    (endM w q).run (frame y ++ tail) = PMF.pure tail := by
  have hf : (frame y).length = fLen w := by simp [hw,fLen]
  rw [endM,run_boundedM _ (ef w).1 (ef w).2,List.take_of_length_le (by omega)]
  simp [endP,run_seq,run_prim,Prim.apply,run_dropL,inputStore,←hf]

def words (H : Word → Word) (y : Word) (i : ℕ) := IteratePassword.history H i y
def cur (H : Word → Word) (y : Word) (i : ℕ) := H^[i] y
theorem snoc (H : Word → Word) (y : Word) (i : ℕ) :
    words H y (i+1) = words H y i ++ [cur H y (i+1)] := by
  induction i generalizing y with
  | zero => simp [words,IteratePassword.history,cur]
  | succ i ih => exact congrArg (List.cons y) (ih (H y))
def pack (v : Word) (ws : List Word) := encodeTuple (v::ws)
theorem pack_eq (v : Word) (ws : List Word) : pack v ws = frame v ++ encodeTuple ws := by
  simp [pack,encodeTuple_cons]
def stateW (H : Word → Word) (y : Word) (i : ℕ) := pack (cur H y i) (words H y i)
noncomputable def step (H : Word → Word) (x : Word) : PMF Word :=
  let xs := Function.invFun encodeTuple x
  let z := H (xs.headD [])
  PMF.pure (pack z (xs.tail ++ [z]))
theorem step_state (H : Word → Word) (y : Word) (i : ℕ) :
    step H (stateW H y i) = PMF.pure (stateW H y (i+1)) := by
  have dec (xs : List Word) : Function.invFun encodeTuple (encodeTuple xs)=xs := Function.leftInverse_invFun encodeTuple_injective xs
  simp [step,stateW,pack,dec,snoc,cur,Function.iterate_succ_apply']
theorem len_cur (H : Word → Word) (w : ℕ) (hlen : ∀ x : Word, x.length=w → (H x).length=w)
    (y : Word) (hy : y.length=w) (i : ℕ) : (cur H y i).length=w := by
  induction i with
  | zero => exact hy
  | succ i ih => apply (show cur H y (i+1)=H (cur H y i) from Function.iterate_succ_apply' ..) ▸ hlen _ ih
theorem words_len (H : Word → Word) (w : ℕ) (hlen : ∀ x : Word, x.length=w → (H x).length=w)
    (y : Word) (hy : y.length=w) (i : ℕ) : (encodeTuple (words H y i)).length=(i+1)*fLen w := by
  induction i generalizing y with
  | zero => simp [words,IteratePassword.history,encodeTuple_cons,encodeTuple_nil,hy,fLen]
  | succ i ih =>
    change (encodeTuple (y::words H (H y) i)).length=_
    rw [encodeTuple_cons,List.length_append,ih _ (hlen _ hy)]
    simp [fLen,hy];ring

noncomputable def overhead (w q : ℕ) := 500000*((GGMHM.KM+6*3^42*65*241)*(w+(startP w).pcount+2)^2)*
  MLoop.loopC (addM w q) (endM w q) (cap w 0) q
theorem cost (M : Machine) (w q : ℕ) : (machine M w q).cost ≤ overhead w q*M.cost^6 := by
  have a := cost_boundedM_le _ (sf w).1 w
  have b := MLoop.cost_loopMachine_le_pow M (addM w q) (endM w q) (cap w 0) q
  exact (Machine.cost_andThenLin_le_mul ..).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b).trans_eq (by simp [overhead];ring))
private theorem enc_append (xs ys : List Word) : encodeTuple (xs++ys) = encodeTuple xs ++ encodeTuple ys := by
  induction xs with
  | nil => simp [encodeTuple_nil]
  | cons x xs ih => simp [encodeTuple_cons,ih,List.append_assoc]
theorem run_machine (M : Machine) (H : Word → Word) (w q : ℕ)
    (hlen : ∀ x : Word, x.length=w → (H x).length=w)
    (hlaw : ∀ x : Word, x.length=w → M.run x=PMF.pure (H x))
    (y : Word) (hy : y.length=w) :
    (machine M w q).run y = PMF.pure (encodeTuple (words H y q)) := by
  let I (j : ℕ) (x : Word) := ∃ i, j+i=q ∧ x=stateW H y i
  have lc := len_cur H w hlen y hy
  have lw := words_len H w hlen y hy
  have size (z : Word) (hz : z.length=w) (i : ℕ) (hi : i≤q) :
      (frame z ++ encodeTuple (words H y i)).length ≤ cap w q := by
    rw [List.length_append,lw,show (frame z).length=fLen w by simp [fLen,hz]]
    unfold cap
    nlinarith [Nat.mul_le_mul_right (fLen w) hi]
  have hr : ∀ j x, I (j+1) x → ∃ u rest, x=frame u ++ rest ∧
      ((M.run u).bind fun z => (addM w q).run (frame z ++ rest)) = step H x := by
    rintro j x ⟨i,hi,rfl⟩
    refine ⟨cur H y i,encodeTuple (words H y i),pack_eq ..,?_⟩
    rw [hlaw _ (lc i),PMF.pure_bind,add_run _ _ _ _ (hlen _ (lc i)) (size _ (hlen _ (lc i)) i (by omega)),step_state]
    congr 1
    rw [stateW,pack_eq,snoc,enc_append]
    simp [cur,Function.iterate_succ_apply',encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have ih : ∀ j x, I (j+1) x → ∀ z ∈ (step H x).support, I j z := by
    rintro j x ⟨i,hi,rfl⟩ z hz
    rw [step_state,PMF.support_pure,Set.mem_singleton_iff] at hz
    exact ⟨i+1,by omega,hz⟩
  have iter (k i : ℕ) : Iterate.kpow (step H) k (stateW H y i) = PMF.pure (stateW H y (i+k)) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      simp only [Iterate.kpow,step_state,PMF.pure_bind,ih]
      congr 2;omega
  have init : stateW H y 0 = frame y ++ frame y := by simp [stateW,cur,words,pack_eq,IteratePassword.history,encodeTuple_cons,encodeTuple_nil]
  rw [machine,Machine.run_andThenLin,start_run _ _ hy,PMF.pure_bind,← init,
    MLoop.run_loopMachine (step H) I hr ih _ _ _ (show I q _ from ⟨0,by omega,rfl⟩)
      (by simp [init,cap,fLen,hy];omega),iter,PMF.pure_bind,Nat.zero_add]
  rw [stateW,pack_eq]
  exact end_run _ _ _ _ (lc q) (size _ (lc q) q le_rfl)

end Foundations.HashHistory
