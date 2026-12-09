import Definitions.Def_Foundations_Yao_PrepRow

/-! Relate the row serializer's tape-level record interpretation to the
one-shot seed bank and to the original abstract hybrid job. -/
namespace Foundations.Yao.PrepRowLaw
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling HybridLayout PrepWriter PrepRow

def data {p : Params} (ι κ j : ℕ) (seed : Word) (v : ℕ → Bool) (w : Fin (nW p)) : Data κ where
  eq := decide (w.val=j)
  lt := decide (w.val<j)
  perm := rOf (OneShotSeed.decode p ι κ seed).1 w
  active := v w
  k0 := kOf (OneShotSeed.decode p ι κ seed).1 w false
  k1 := kOf (OneShotSeed.decode p ι κ seed).1 w true
  ideal := block p κ seed w
  len0 := length_kOf _ w.isLt _
  len1 := length_kOf _ w.isLt _

theorem pack_get (j start : ℕ) (rs : List HybridRecords.Wire) (i : ℕ) (hi : i < rs.length) :
    (HybridRecords.pack j start rs)[i]'(by rw [PrepBank.length_pack];exact hi) =
      HybridRecords.record j (start+i) rs[i] := by
  induction rs generalizing start i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero => simp [HybridRecords.pack]
    | succ i => simpa [HybridRecords.pack,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (start+1) i (by simpa using hi)

theorem get_record {p : Params} (ι κ j : ℕ) (seed : Word) (v : ℕ → Bool) (w : Fin (nW p)) :
    (PrepBank.records p ι κ j seed v).getD w [] = (data ι κ j seed v w).raw := by
  have h : w.val < (wires p ι κ seed v).length := by simpa [wires] using w.isLt
  have ht : w.val < (PrepBank.records p ι κ j seed v).length := by simpa [PrepBank.records,PrepBank.length_pack] using h
  rw [List.getD_eq_getElem _ _ ht]
  apply (pack_get j 0 _ _ h).trans
  let t := (OneShotSeed.decode p ι κ seed).1
  simp [wires,HybridRecords.record,HybridRecords.flags,data,Data.raw,raw,rOf,kOf,w.isLt,Turing.MultiTapeTM.frame,List.append_assoc]

theorem data_key {p : Params} (ι κ j : ℕ) (seed : Word) (v : ℕ → Bool) (w : Fin (nW p)) (u : Bool) :
    (data ι κ j seed v w).key u = kOf (OneShotSeed.decode p ι κ seed).1 w u := by cases u <;> rfl

theorem data_token {p : Params} (ι κ j : ℕ) (seed : Word) (v : ℕ → Bool) (w : Fin (nW p)) (u : Bool) :
    (data ι κ j seed v w).token u =
      tokOf (rOf (OneShotSeed.decode p ι κ seed).1) (kOf (OneShotSeed.decode p ι κ seed).1) w u := by
  change xor u _ :: (data ι κ j seed v w).key u = xor u _ :: _
  rw [data_key];rfl

theorem data_drop {p : Params} (ι κ j : ℕ) (seed : Word) (v : ℕ → Bool) (w : Fin (nW p)) (u : Bool) :
    (xor u (data ι κ j seed v w).active && (data ι κ j seed v w).lt) = idl v j w u := by
  cases u <;> cases hv : v w <;> by_cases hl : w.val < j <;> simp [data,idl,hv,hl]

theorem data_tag {p : Params} (ι κ j : ℕ) (seed : Word) (hs : seed.length = OneShotSeed.count p κ)
    (v : ℕ → Bool) (w : Fin (nW p)) (u : Bool) (h : Word → Word) (t : Fin p.gates) (a b side : Bool) :
    let z := pt ι t a b side
    let d := OneShotSeed.decode p ι κ seed
    (data ι κ j seed v w).tag u ((h z).take (κ+1)) (index ι p.gates z) =
      HybridRow.tag (HybridRowSpec.alt v j h (d.1,HybridCoins.extendRF d.2) w u z) := by
  intro z d
  let y : ↥(HybridCoins.points p.gates ι) := ⟨PRF.wordFun (ι+3) z,HybridCoins.mem_points t.isLt a b side⟩
  have hlen : z.length = ι+3 := length_pt ..
  have hy : PRF.funWord y.val = z := by change PRF.funWord (PRF.wordFun _ z) = z; rw [← hlen,PRF.funWord_wordFun]
  have hidx : index ι p.gates z = (OneShotSeed.slot y).val := by simp [index,OneShotSeed.slot,hy]
  have hrf : rfW (rfOf (d.1,HybridCoins.extendRF d.2) w) z = PRF.funWord (d.2 (w,y)) := by
    simp [rfW,rfOf,w.isLt,HybridCoins.extendRF,y.property,y]
  have hh := block_at κ seed hs w y
  change _ = PRF.funWord (d.2 (w,y)) at hh
  simp only [Data.tag,data,HybridRowSpec.alt,hidx,hh,← hrf,idl]
  have eqn (a b : Bool) : (a = !b) ↔ a ≠ b := by cases a <;> cases b <;> decide
  by_cases he : w.val=j
  · subst j; by_cases hv : u=v w <;> simp [eqn,hv,HybridRow.tag]
  · by_cases hl : w.val<j <;> by_cases hv : u=v w <;> simp [he,hl,hv,HybridRow.tag]

theorem row_law {p : Params} (ι κ k j : ℕ) (F : Word → Word → Word) (f : Circuit) (x bank seed : Word)
    (hs : seed.length = OneShotSeed.count p κ) (h : Word → Word)
    (hb : bank = HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)) (t : Fin p.gates)
    (g : ℕ × ℕ) (a b : Bool) (env : Env) :
    let V := val f x
    let C : Fin (nW p) := ⟨p.inputs+1+t,by unfold nW; omega⟩
    let A : Fin (nW p) := ⟨rd p.inputs t g.1,(rd_lt ..).trans C.isLt⟩
    let D : Fin (nW p) := ⟨rd p.inputs t g.2,(rd_lt ..).trans C.isLt⟩
    let E := HybridBatch.seedEnv p ι κ F j f x bank seed
    let pw := PRF.paramsWord (prfParams k κ ι)
    env 3 = (data ι κ j seed V A).raw → env 4 = (data ι κ j seed V D).raw →
    env 5 = (data ι κ j seed V C).raw → env 20 = (h (pt ι t a b false)).take (κ+1) →
    env 21 = (h (pt ι t a b true)).take (κ+1) →
    (PrepRow.row pw κ ι p.gates t a b).value env = (HybridBatch.entry E pw t g a b).1 := by
  intro V C A D E pw hA hD hC h0 h1
  let H := OneShotLocal.read (HostBatch.points ι p.gates) bank
  have hh (side : Bool) : H (pt ι t a b side) = (h (pt ι t a b side)).take (κ+1) := by
    rw [show H = OneShotLocal.read _ bank from rfl,hb]
    exact OneShotLocal.read_reply _ _ _ _ (OneShotLocal.mem_points t.isLt ..)
  have hhost (side : Bool) : (h (pt ι t a b side)).take (κ+1) = (H (pt ι t a b side)).take (κ+1) := by simp [hh]
  have hz := value_row _ _ _ env hA hD hC (h0 ▸ List.length_take_le ..) (h1 ▸ List.length_take_le ..)
    pw ι p.gates t a b
  rw [h0,h1,hhost false,hhost true] at hz
  simp only [data_key,data_drop,data_token,data_tag ι κ j seed hs] at hz
  exact hz

end Foundations.Yao.PrepRowLaw
