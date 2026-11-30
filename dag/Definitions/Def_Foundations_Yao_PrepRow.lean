import Definitions.Def_Foundations_Yao_PrepWriter
import Definitions.Def_Foundations_Yao_PrepBank
import Definitions.Def_Foundations_Yao_HybridBatch

/-! Emit a routed physical row directly into the queue, including all nested
frame delimiters. Conditional masks can have any length through the token width. -/
namespace Foundations.Yao.PrepRow
open SigabaNeo SigabaNeo.Tape Cslib Garbling PrepWriter HybridRecords HybridLayout

structure Flag where
  bit : Env → Bool
  pick : Writer → Writer → Writer
  law : ∀ a b e, (pick a b).value e = if bit e then a.value e else b.value e

def atBit (r : Fin 40) (n : ℕ) : Flag := ⟨fun e => hd ((e r).drop n),test r n,fun _ _ _ => rfl⟩
def invert (p : Flag) : Flag := ⟨fun e => !p.bit e,fun a b => p.pick b a,by
  intro a b e;rw [p.law];cases p.bit e <;> rfl⟩
def both (p q : Flag) : Flag := ⟨fun e => p.bit e && q.bit e,fun a b => p.pick (q.pick a b) b,by
  intro a b e;rw [p.law,q.law];cases p.bit e <;> rfl⟩
def eitherF (p q : Flag) : Flag := invert (both (invert p) (invert q))
def parity (p q : Flag) : Flag := ⟨fun e => xor (p.bit e) (q.bit e),
  fun a b => p.pick (q.pick b a) (q.pick a b),by
    intro a b e;simp only [p.law,q.law];cases p.bit e <;> cases q.bit e <;> rfl⟩
def semantic (r : Fin 40) (a : Bool) := if a then invert (atBit r 2) else atBit r 2
def inactive (r : Fin 40) (u : Flag) := parity u (atBit r 4)
def dropped (r : Fin 40) (u : Flag) := both (inactive r u) (atBit r 1)
def key (r : Fin 40) (κ : ℕ) (u : Flag) := u.pick (slice r (6+κ) κ) (slice r 6 κ)
def token (r : Fin 40) (κ : ℕ) (u : Flag) := cat
  ((parity u (atBit r 2)).pick (lit [true]) (lit [false])) (key r κ u)
def over (r host : Fin 40) (κ idx : ℕ) (u : Flag) := (inactive r u).pick
  ((atBit r 0).pick (cat (lit [true]) (slice host 0 (κ+1)))
    ((atBit r 1).pick (cat (lit [true]) (slice r (6+2*κ+idx*(κ+1)) (κ+1))) (lit []))) (lit [])

def raw (eq lt perm active : Bool) (k0 k1 ideal : Word) : Word := [eq,lt,perm,true,active,false] ++ k0 ++ k1 ++ ideal
structure Data (κ : ℕ) where
  eq : Bool
  lt : Bool
  perm : Bool
  active : Bool
  k0 : Word
  k1 : Word
  ideal : Word
  len0 : k0.length = κ
  len1 : k1.length = κ

def Data.raw {κ : ℕ} (v : Data κ) := PrepRow.raw v.eq v.lt v.perm v.active v.k0 v.k1 v.ideal
def Data.key {κ : ℕ} (v : Data κ) (u : Bool) := if u then v.k1 else v.k0
def Data.token {κ : ℕ} (v : Data κ) (u : Bool) := xor u v.perm :: v.key u
def Data.tag {κ : ℕ} (v : Data κ) (u : Bool) (h : Word) (idx : ℕ) :=
  if u = v.active then [] else if v.eq then true :: h else if v.lt then
    true :: (v.ideal.drop (idx*(κ+1))).take (κ+1) else []

theorem flags {κ : ℕ} (v : Data κ) (r : Fin 40) (e : Env) (hr : e r = v.raw) :
    (atBit r 0).bit e = v.eq ∧ (atBit r 1).bit e = v.lt ∧
    (atBit r 2).bit e = v.perm ∧ (atBit r 4).bit e = v.active := by
  simp [atBit,hr,Data.raw,raw,hd]

theorem semantic_bit {κ : ℕ} (v : Data κ) (r : Fin 40) (a : Bool) (e : Env) (hr : e r = v.raw) :
    (semantic r a).bit e = xor a v.perm := by
  have h := (flags v r e hr).2.2.1
  cases a <;> simp [semantic,invert,h]

theorem key_value {κ : ℕ} (v : Data κ) (r : Fin 40) (u : Flag) (e : Env) (hr : e r = v.raw) :
    (key r κ u).value e = v.key (u.bit e) := by
  rw [key,u.law]
  have h6 : (e r).drop 6 = v.k0 ++ (v.k1 ++ v.ideal) := by simp [hr,Data.raw,raw,List.append_assoc]
  have hk : (v.k0 ++ (v.k1 ++ v.ideal)).drop κ = v.k1 ++ v.ideal := by simpa only [v.len0] using (List.drop_append_length (l₁ := v.k0) (l₂ := v.k1 ++ v.ideal))
  cases u.bit e
  · simpa [slice,Data.key,h6,← v.len0]
  · change ((e r).drop (6+κ)).take κ = v.k1
    rw [← List.drop_drop,h6,hk]
    simpa only [v.len1] using (List.take_left (l₁ := v.k1) (l₂ := v.ideal))

theorem token_value {κ : ℕ} (v : Data κ) (r : Fin 40) (u : Flag) (e : Env) (hr : e r = v.raw) :
    (token r κ u).value e = v.token (u.bit e) := by
  change ((parity u (atBit r 2)).pick _ _).value e ++ _ = _
  rw [Flag.law,key_value v r u e hr]
  change (if xor (u.bit e) ((atBit r 2).bit e) then [true] else [false]) ++ _ = _
  rw [(flags v r e hr).2.2.1]
  cases hh : xor (u.bit e) v.perm <;> simp [Data.token,hh]

theorem drop_bit {κ : ℕ} (v : Data κ) (r : Fin 40) (u : Flag) (e : Env) (hr : e r = v.raw) :
    (dropped r u).bit e = (xor (u.bit e) v.active && v.lt) := by
  change (xor (u.bit e) ((atBit r 4).bit e) && (atBit r 1).bit e) = _
  rw [(flags v r e hr).2.2.2,(flags v r e hr).2.1]

theorem over_value {κ : ℕ} (v : Data κ) (r host : Fin 40) (idx : ℕ) (u : Flag) (e : Env)
    (hr : e r = v.raw) (hh : (e host).length ≤ κ+1) :
    (over r host κ idx u).value e = v.tag (u.bit e) (e host) idx := by
  obtain ⟨h0,h1,h2,h4⟩ := flags v r e hr
  have hs : ((e r).drop (6+2*κ+idx*(κ+1))).take (κ+1) = (v.ideal.drop (idx*(κ+1))).take (κ+1) := by
    have hp : ([v.eq,v.lt,v.perm,true,v.active,false] ++ v.k0 ++ v.k1).length = 6+2*κ := by simp [v.len0,v.len1];omega
    rw [hr,Data.raw,raw,← hp,← List.drop_drop,List.drop_append_length]
  simp only [over,Flag.law,h0,h1,cat,lit,slice,List.drop_zero,List.take_of_length_le hh,hs]
  change (if xor (u.bit e) ((atBit r 4).bit e) then _ else _) = _
  rw [h4]
  cases u.bit e <;> cases ha : v.active <;> simp [Data.tag,ha]

def index (ι g : ℕ) (z : Word) := (HostBatch.points ι g).idxOf z
def row (pw : Word) (κ ι g t : ℕ) (a b : Bool) : Writer :=
  let u := semantic 3 a
  let v := semantic 4 b
  let z := pt ι t a b false
  let z' := pt ι t a b true
  tuple [tuple [lit pw,key 3 κ u,lit z],tuple [lit pw,key 4 κ v,lit z'],
    over 3 20 κ (index ι g z) u,over 4 21 κ (index ι g z') v,
    (eitherF (dropped 3 u) (dropped 4 v)).pick (lit (zerosW (κ+1))) (token 5 κ (invert (both u v)))]

theorem value_row {κ : ℕ} (A D C : Data κ) (e : Env) (hA : e 3=A.raw) (hD : e 4=D.raw) (hC : e 5=C.raw)
    (hh : (e 20).length ≤ κ+1) (hh' : (e 21).length ≤ κ+1) (pw : Word) (ι g t : ℕ) (a b : Bool) :
    let u := xor a A.perm
    let v := xor b D.perm
    let z := pt ι t a b false
    let z' := pt ι t a b true
    (row pw κ ι g t a b).value e = encodeTuple [encodeTuple [pw,A.key u,z],encodeTuple [pw,D.key v,z'],
      A.tag u (e 20) (index ι g z),D.tag v (e 21) (index ι g z'),
      if (xor u A.active && A.lt) || (xor v D.active && D.lt) then zerosW (κ+1) else C.token (!(u && v))] := by
  simp only [row,value_tuple,List.map_cons,List.map_nil,lit,key_value A _ _ _ hA,key_value D _ _ _ hD,
    over_value A _ _ _ _ _ hA hh,over_value D _ _ _ _ _ hD hh',Flag.law,token_value C _ _ _ hC]
  change encodeTuple [_,_,_,_,if !(!((dropped 3 (semantic 3 a)).bit e) && !((dropped 4 (semantic 4 b)).bit e))
    then _ else C.token (!((semantic 3 a).bit e && (semantic 4 b).bit e))] = _
  rw [drop_bit A _ _ _ hA,drop_bit D _ _ _ hD]
  simp [semantic_bit A _ _ _ hA,semantic_bit D _ _ _ hD]

end Foundations.Yao.PrepRow
