import Definitions.Def_Foundations_Cascade_LazySim
import Definitions.Def_Foundations_Cascade_RedLookup

/-! # Tape representation of lazy cascade nodes

Each random node contains an encoded child table. A planted node and a keyed node
with an empty key are distinguishable even when the key length is zero.
The two lookup theorems use clocks depending only on public size bounds.
-/
namespace Foundations.Cascade.CacheLookup
open SigabaNeo Cslib LazyChildren LazySim GGM GGMHM RedLookup

def children (T : GGM.Table) : VTable := T.map fun e => (e.1,false,e.2)

def payload : Cell → Bool × Word
  | .inl T => (true, tableWord (children T))
  | .inr none => (false, [])
  | .inr (some k) => (false, true::k)

def nodes (ts : Nodes) := ts.map fun e => (e.1,payload e.2)

def childBound (n k : ℕ) := 2*n + 2*k + 6
def nodeBound (ell n k t : ℕ) :=
  2*(ell*(2*n+1)) + 2*(t*(2*childBound n k+1)+k+1) + 6
def inputBound (q e t : ℕ) := 2*q+2*(t*(2*e+1))+2

def CellsOK (n k t : ℕ) : Cell → Prop
  | .inl T => T.length ≤ t ∧ ∀ e∈T, e.1.length ≤ n ∧ e.2.length ≤ k
  | .inr none => True
  | .inr (some key) => key.length ≤ k

def NodesOK (ell n k t : ℕ) (ts : Nodes) := ts.length ≤ t ∧
  ∀ e∈ts, (e.1.length ≤ ell ∧ ∀ x∈e.1, x.length ≤ n) ∧ CellsOK n k t e.2

theorem child_entries {n k : ℕ} {T : GGM.Table}
    (h : ∀ e∈T, e.1.length ≤ n ∧ e.2.length ≤ k) :
    ∀ z ∈ children T, EntOK (childBound n k) z := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  have := h e he
  simp [EntOK,encE,PRFMAC.length_three,childBound]
  omega

theorem payload_length {n k t : ℕ} {v : Cell} (h : CellsOK n k t v) :
    (payload v).2.length ≤ t*(2*childBound n k+1)+k+1 := by
  cases v with
  | inr o => cases o <;> simp_all [CellsOK,payload] <;> omega
  | inl T =>
    obtain ⟨ht,he⟩ := h
    have hh := length_tableWord _ (children T) (child_entries he)
    simp only [children,List.length_map] at hh
    exact (hh.trans (Nat.mul_le_mul_right _ ht)).trans (by omega)

theorem key_length {ell n : ℕ} {xs : List Word}
    (h : xs.length ≤ ell ∧ ∀ x∈xs,x.length ≤ n) :
    (encodeTuple xs).length ≤ ell*(2*n+1) :=
  (Glue.length_encodeTuple_le xs n h.2).trans (Nat.mul_le_mul_right _ h.1)

theorem node_entries {ell n k t : ℕ} {ts : Nodes} (h : NodesOK ell n k t ts) :
    ∀ z ∈ tagged (nodes ts), EntOK (nodeBound ell n k t) z := by
  intro z hz
  obtain ⟨z',hz',rfl⟩ := List.mem_map.mp hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz'
  obtain ⟨hkey,hv⟩ := h.2 e he
  have := key_length hkey
  have := payload_length hv
  simp [EntOK,encE,PRFMAC.length_three,nodeBound]
  omega

theorem lookup_input_length {T : VTable} {t e q : ℕ} {x : Word} (hx : x.length ≤ q)
    (ht : T.length ≤ t) (he : ∀ a∈T, EntOK e a) :
    (encodeTuple [x,tableWord T]).length ≤ inputBound q e t := by
  have h := (length_tableWord e T he).trans (Nat.mul_le_mul_right _ ht)
  rw [PRFMAC.length_two]
  unfold inputBound
  omega

theorem lookup_children {n k t : ℕ} {T : GGM.Table} {x : Word} (hx : x.length ≤ n)
    (ht : T.length ≤ t) (he : ∀ e∈T,e.1.length ≤ n ∧ e.2.length ≤ k) :
    (lookupM (childBound n k) t (inputBound n (childBound n k) t)).run
      (encodeTuple [x,tableWord (children T)]) =
      PMF.pure (resultWord ((GGM.look T x).map (false,·))) := by
  have hl : (children T).length ≤ t := by simpa [children] using ht
  rw [run_lookupM _ _ _ _ _ hl (child_entries he)
    (lookup_input_length hx hl (child_entries he))]
  simp [GGM.look,GGM.lookV,children,List.find?_map,Function.comp_def,Option.map_map]

theorem lookup_nodes {ell n k t : ℕ} {ts : Nodes} {xs : List Word} (h : NodesOK ell n k t ts)
    (hx : xs.length ≤ ell ∧ ∀ x∈xs,x.length ≤ n) :
    (lookupM (nodeBound ell n k t) t (inputBound (ell*(2*n+1)) (nodeBound ell n k t) t)).run
      (encodeTuple [encodeTuple xs,tableWord (tagged (nodes ts))]) =
      PMF.pure (resultWord ((lookN ts xs).map payload)) := by
  have hl : (nodes ts).length ≤ t := by simpa [nodes] using h.1
  have hl' : (tagged (nodes ts)).length ≤ t := by simpa [tagged] using hl
  rw [run_node_lookup _ _ _ _ _ hl (node_entries h)
    (lookup_input_length (key_length hx) hl' (node_entries h))]
  rw [nodes,lookN_map]

end Foundations.Cascade.CacheLookup
