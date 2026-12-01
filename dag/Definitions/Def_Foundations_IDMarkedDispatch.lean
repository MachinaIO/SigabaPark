import Definitions.Def_Foundations_IDHostFields
/-! # Marked-slot request validation on adversarial bit strings
The native dispatcher compares the complete input to the canonical encoding
of the designated slot and the decoded message. A singleton tuple requests
forwarding, including when its payload is empty. An empty word stays local. -/
namespace Foundations.IDMarkedDispatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open GlueP GGMHM ElGamalM IDHostCircuit MerkleBounds
def code : Prog 42 := .prim (.eq 1 2 9) ⨾ .ifBit 9 (.prim (.copy 41 3)) (.prim (.copy 41 4))
noncomputable def select (N : ℕ) : ShamirRoot.Stage :=
  ⟨parseM [1,2,3,4] code (N+1) N,_,cost_parseM_le _ (show code.LoopFree from ⟨trivial,trivial,trivial⟩) _ _⟩
theorem select_run (N : ℕ) (x y t f : W) (bound : (encodeTuple [x,y,t,f]).length ≤ N) :
    (select N).M.run (encodeTuple [x,y,t,f])=PMF.pure (if x=y then t else f) := by
  have fields (w : W) (h : w∈[x,y,t,f]) := (Cascade.PacketRoute.field_len _ _ h).trans bound
  rw [select,run_parseM _ (by unfold Reserved;decide) _ (show code.LoopFree from ⟨trivial,trivial,trivial⟩)
    (show code.CoinFree from rfl) _ _ [x,y,t,f] rfl (by intro w h;have H := fields w h;omega) bound]
  by_cases he : x=y <;> simp [code,run_seq,run_ifBit,run_prim,Prim.apply,hd,ld,updApp,he,Function.update_apply]
variable {I : Type} {z : I → ℕ} {a : Input I z}
noncomputable def choose (x y t f : Wire a) : Wire a :=
  let u := tupleW [x,y,t,f]
  u.feed (fun i => select (u.gate i).bound) (fun i s => if x.value i s=y.value i s then t.value i s else f.value i s)
    (by intro i s;have b := u.fits i s;rw [tuple_value] at b ⊢;exact select_run _ _ _ _ _ b) (by
      have h := u.cost
      simp only [select,code,pcount,List.length_cons,List.length_nil]
      repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
def canonical {r : ℕ} (j : Fin r) (w : W) := encodeTuple [unary j,nth 1 w]
theorem read_iff {r : ℕ} (j : Fin r) (w m : W) :
    IDRepeatedHost.readSlot w=some (j,m) ↔ w=encodeTuple [unary j,m] := by
  constructor
  · intro h
    unfold IDRepeatedHost.readSlot at h
    cases e : decodeArgs 2 w with
    | none => simp [e] at h
    | some ws =>
      obtain ⟨len,hw⟩ := EtM.decodeArgs_some e
      obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp len
      rw [e] at h
      change ((ID.decodeIndex u).bind fun n => if h : n < r then some ((⟨n,h⟩ : Fin r),v) else none)=some (j,m) at h
      by_cases eu : u=unary u.length
      · by_cases lt : u.length<r
        · have d : ID.decodeIndex u=some u.length := if_pos eu
          rw [d] at h
          change (if h : u.length<r then some ((⟨u.length,h⟩ : Fin r),v) else none)=some (j,m) at h
          simp only [dif_pos lt,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨hj,rfl⟩ := h
          rw [←hj,←hw];exact congrArg (fun q => encodeTuple [q,v]) eu
        · have d : ID.decodeIndex u=some u.length := if_pos eu
          rw [d] at h
          change (if h : u.length<r then some ((⟨u.length,h⟩ : Fin r),v) else none)=some (j,m) at h
          simp [lt] at h
      · simp [ID.decodeIndex,eu] at h
  · rintro rfl
    have dec := CPACipher.decodeArgs_encodeTuple [unary j,m]
    unfold IDRepeatedHost.readSlot;rw [show decodeArgs 2 (encodeTuple [unary j,m])=some [unary j,m] from dec];simp [ID.decodeIndex,unary,j.isLt]
noncomputable def gate (x tag : Wire a) := choose x (tupleW [tag,x.atField 1]) (tupleW [x.atField 1]) (literal a [])
theorem marked {r : ℕ} (j : Fin r) (x tag : Wire a) (i : I) (s : a.D i) (ht : tag.value i s=unary j) :
    ((gate x tag).gate i).M.run (a.word i s)=PMF.pure
      (if IDRepeatedHost.readSlot (x.value i s)=some (j,nth 1 (x.value i s)) then encodeTuple [nth 1 (x.value i s)] else []) := by
  rw [(gate x tag).run];simp only [read_iff]
  change PMF.pure (if _ then _ else _)=_
  simp only [tuple_value,List.map_cons,List.map_nil,value_at,ht];rfl
end Foundations.IDMarkedDispatch
