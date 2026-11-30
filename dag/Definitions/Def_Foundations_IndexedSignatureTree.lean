import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup

/-! # Indexed-signature certification trees

Boneh–Shoup §§14.6.2–14.6.4, Figure 14.7. Each proper nonempty prefix
determines a key pair from the PRF seed. Each indexed signature authenticates
either the next public key or the final message. Nonce-based signing supplies
the leaf explicitly. Stateless signing draws a leaf independently for each
query. The root has a separately generated key. -/
namespace Foundations.IndexedSignatureTree

variable {I K S W C : Type}
abbrev Node (I : Type) := List I

/-- `W` is the common bitstring space for messages and encoded child keys. -/
def signPath (key : Node I → K × S) (serial : K → W) (sign : S → I → W → C)
    (m : W) : Node I → List I → List (K × C) × Option C
  | _, [] => ([],none)
  | v, [i] => ([],some (sign (key v).2 i m))
  | v, i::j::rest =>
    let child := v++[i]
    let tail := signPath key serial sign m child (j::rest)
    (((key child).1,sign (key v).2 i (serial (key child).1))::tail.1,tail.2)

def check (serial : K → W) (verify : K → I → W → C → Prop)
    (m : W) : K → List I → List (K × C) → Option C → Prop
  | pk, [i], [], some c => verify pk i m c
  | pk, i::j::rest, (child,c)::cs, final =>
      verify pk i (serial child) c ∧ check serial verify m child (j::rest) cs final
  | _, _, _, _ => False

theorem correct (key : Node I → K × S) (serial : K → W)
    (sign : S → I → W → C) (verify : K → I → W → C → Prop)
    (hc : ∀ v i w, verify (key v).1 i w (sign (key v).2 i w)) (m : W) :
    ∀ (v : Node I) (i : I) (rest : List I),
      let σ := signPath key serial sign m v (i::rest)
      check serial verify m (key v).1 (i::rest) σ.1 σ.2
  | v,i,[] => hc v i m
  | v,i,j::rest => ⟨hc ..,correct key serial sign verify hc m _ j rest⟩

/-- The log records the input at each indexed signing call. An internal edge
can only certify its assigned child's key. At a leaf the adversary's fresh
message has never been signed. These conditions concern signing inputs only,
so different valid signatures on a previously signed input are harmless. -/
theorem extract (key : Node I → K × S) (serial : K → W) (hinj : Function.Injective serial)
    (verify : K → I → W → C → Prop) (seen : Node I → I → W → Prop) (m : W) :
    ∀ (v : Node I) (i : I) (rest : List I) (cs : List (K × C)) (last : Option C),
    (∀ a j b, a ++ j::b = i::rest → b ≠ [] →
      ∀ w, seen (v++a) j w → w = serial (key ((v++a)++[j])).1) →
    (∀ a j, a++[j] = i::rest → ¬seen (v++a) j m) →
    check serial verify m (key v).1 (i::rest) cs last →
    ∃ u j w c, ¬seen u j w ∧ verify (key u).1 j w c
  | v,i,[],[],some c,_,hl,hv => ⟨v,i,m,c,by simpa using hl [] i rfl,hv⟩
  | _,_,[],[],none,_,_,hv => False.elim hv
  | _,_,[],_::_,_,_,_,hv => by cases ‹Option C› <;> contradiction
  | _,_,_::_,[],_,_,_,hv => False.elim hv
  | v,i,j::r,(pk,c)::cs,last,hi,hl,hv => by
    classical
    obtain ⟨hc,hv⟩ := hv
    by_cases hs : seen v i (serial pk)
    · have hpk : pk = (key (v++[i])).1 := hinj (by simpa using hi [] i (j::r) rfl (by simp) _ (by simpa using hs))
      subst pk
      apply extract key serial hinj verify seen m (v++[i]) j r cs last _ _ hv
      · intro a l b hab hb w hw
        simpa [List.append_assoc] using hi (i::a) l b (by simp [hab]) hb w (by simpa using hw)
      · intro a l hab
        simpa [List.append_assoc] using hl (i::a) l (by simp [hab])
    · exact ⟨v,i,serial pk,c,hs,hc⟩

/-- Distinct nonces select distinct leaves even if the key generator happens
to produce equal keys. -/
theorem nonce_leaves {d : ℕ} {ns : List (Fin d → I)} (hn : ns.Nodup) :
    (ns.map List.ofFn).Nodup := hn.map (fun _ _ h => List.ofFn_injective h)

end Foundations.IndexedSignatureTree
