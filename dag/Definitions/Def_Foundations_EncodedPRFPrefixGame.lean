import Definitions.Def_Foundations_EncodedPRFExperiment
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! # Deterministic prefix-free encodings against the Foundations prefix-free challenger
The usual source oracle caches answers to repeated messages and has no prefix test.
Encoded requests are distinct for distinct valid messages. The proof relates both
caches, removes the prefix test on reachable states, and bounds malformed requests. -/
namespace Foundations.EncodedPRFPrefixGame
open SigabaNeo SigabaNeo.Tape Cslib EncodedPRFForward PrefixFreePRF
abbrev Blocks := List W
abbrev Table := List (Blocks × W)
abbrev O := Fin 1 × W → StateT Table PMF W

open Classical in
noncomputable def ordinary (b : W → Blocks) (g : Blocks → PMF W) : O := fun q st =>
  let v := b q.2
  if v = [] then PMF.pure ([],st) else
    match st.find? (fun e => decide (e.1 = v)) with
    | some e => PMF.pure (e.2,st)
    | none => (g v).map fun y => (y,st++[(v,y)])

def good (b : W → Blocks) (s : Table) := ∀ e ∈ s, ∃ w, e.1 = b w ∧ b w ≠ []

theorem ordinary_inv (b : W → Blocks) (g : Blocks → PMF W) (q : Fin 1 × W) (s : Table)
    (h : good b s) (r : W × Table) (hr : r ∈ (ordinary b g q s).support) : good b r.2 := by
  simp only [ordinary] at hr
  split at hr
  next => rw [PMF.mem_support_pure_iff] at hr; subst r; exact h
  next hn =>
    split at hr
    next => rw [PMF.mem_support_pure_iff] at hr; subst r; exact h
    next =>
      obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      intro e he
      rcases List.mem_append.mp he with old|last
      · exact h e old
      · simp at last; cases last; exact ⟨q.2,rfl,hn⟩

theorem decode_tuple (s : Blocks) : decodeBy tupleEmb (encodeTuple s) = some s := by
  unfold decodeBy
  split
  next h => exact congrArg some (tupleEmb.injective h.choose_spec)
  next h => exact False.elim (h ⟨s,rfl⟩)

theorem ordinary_step (p : Params) (b : W → Blocks) (g : Blocks → PMF W)
    (valid : ∀ w, b w ≠ [] → IsInput p (b w))
    (pf : ∀ w v, b w ≠ [] → b v ≠ [] → ¬ ProperPrefix (b w) (b v))
    (q : Fin 1 × W) (s : Table) (hs : good b s) :
    pfOracle p g (0,encodeTuple (b q.2)) s = ordinary b g q s := by
  classical
  unfold pfOracle ordinary
  rw [decode_tuple]
  by_cases hn : b q.2 = []
  · simp [hn]
  · have ha : ∀ e ∈ s, ¬ProperPrefix (b q.2) e.1 ∧ ¬ProperPrefix e.1 (b q.2) := by
      intro e he
      obtain ⟨w,hw,hv⟩ := hs e he
      rw [hw]
      exact ⟨pf _ _ hn hv,pf _ _ hv hn⟩
    have hx : b q.2 ≠ [] ∧ IsInput p (b q.2) ∧ ∀ e ∈ s, ¬ProperPrefix (b q.2) e.1 ∧ ¬ProperPrefix e.1 (b q.2) := ⟨hn,valid _ hn,ha⟩
    simp only [if_pos hx,if_neg hn]
    all_goals congr! 4

def short (L : ℕ) (s : Table) := ∀ e ∈ s, e.2.length ≤ L

theorem bounded (p : Params) (g : Blocks → PMF W)
    (hg : ∀ v, IsInput p v → ∀ y ∈ (g v).support, y.length ≤ p.outLen)
    (q : Fin 1 × W) (s : Table) (hs : short p.outLen s) (r : W × Table)
    (hr : r ∈ (pfOracle p g q s).support) : r.1.length ≤ p.outLen ∧ short p.outLen r.2 := by
  classical
  unfold pfOracle at hr
  split at hr
  next v _ =>
    split at hr
    next hv =>
      split at hr
      next e he =>
        rw [PMF.mem_support_pure_iff] at hr; subst r
        exact ⟨hs e (List.mem_of_find?_eq_some he),hs⟩
      next =>
        obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        have hlen := hg v hv.2.1 y hy
        refine ⟨hlen,?_⟩
        intro e he
        rcases List.mem_append.mp he with old|last
        · exact hs _ old
        · simp at last; cases last; exact hlen
    next => rw [PMF.mem_support_pure_iff] at hr; subst r; exact ⟨Nat.zero_le _,hs⟩
  next => rw [PMF.mem_support_pure_iff] at hr; subst r; exact ⟨Nat.zero_le _,hs⟩

noncomputable def safe (p : Params) (g : Blocks → PMF W) : O := open Classical in
  fun q s => if short p.outLen s then pfOracle p g q s else PMF.pure ([],[])

theorem agree {S : Type} {o o' : Fin 1 × W → StateT S PMF W} (h : S → Prop)
    (step : ∀ q s, h s → o q s = o' q s)
    (inv : ∀ q s, h s → ∀ r ∈ (o q s).support, h r.2)
    (A : Machine 1) (x : W) (s : S) (hs : h s) : A.runWith o x s = A.runWith o' x s := by
  have eq := ProbOracleComp.runWith_map_state_of_invariant o o' id h
    (fun q s hh a s' hr => inv q s hh (a,s') hr)
    (by intro q s hh; change (o q s).map id = _; rw [PMF.map_id]; exact step q s hh)
    (A.machine.runOracle A.time x) s hs
  change (A.runWith o x s).map id = A.runWith o' x s at eq
  rwa [PMF.map_id] at eq

theorem run_eq (p : Params) (b : W → Blocks) (g : Blocks → PMF W)
    (hg : ∀ v, IsInput p v → ∀ y ∈ (g v).support, y.length ≤ p.outLen)
    (valid : ∀ w, b w ≠ [] → IsInput p (b w))
    (pf : ∀ w v, b w ≠ [] → b v ≠ [] → ¬ ProperPrefix (b w) (b v))
    (P : Prog 6) (A : Machine 1) (B : ℕ) (hl : P.LoopFree) (hc : P.CoinFree)
    (he : clean P (encodeTuple ∘ b) A.time)
    (hb : ∀ q : W, q.length ≤ A.time → (encodeTuple (b q)).length ≤ B) (x : W) :
    (reduction P A B p.outLen).runWith (pfOracle p g) x [] = A.runWith (ordinary b g) x [] := by
  classical
  let e := encodeTuple ∘ b
  let S := safe p g
  have sh : short p.outLen [] := by simp [short]
  have len (q : W) (t : Table) (r : W × Table) (hr : r ∈ (S (0,e q) t).support) :
      r.1.length ≤ p.outLen := by
    by_cases h : short p.outLen t
    · exact (bounded p g hg _ t h r (by simpa [S,safe,h] using hr)).1
    · simp [S,safe,h] at hr; subst r; simp
  rw [agree (short p.outLen) (o' := S) (fun q t ht => by simp [S,safe,ht])
    (fun q t ht r hr => (bounded p g hg q t ht r hr).2) _ x [] sh,
    machine_law S P e A B p.outLen hl hc he hb len]
  let plain : O := fun q => S (0,e q.2)
  have proj := Relay.runWith_stateMap (joined S e) plain Prod.snd
    (by intro q s; simp [joined,plain,PMF.map_comp,Function.comp_def]; exact (PMF.map_id _).symm)
    (A.machine.runOracle A.time x) ((),[])
  change A.runWith plain x [] = (A.runWith (joined S e) x ((),[])).map _ at proj
  rw [← proj]
  symm
  apply agree (fun s => good b s ∧ short p.outLen s) _ _ _ _ _ ⟨by simp [good],sh⟩
  · intro q s h
    simpa [plain,S,safe,h.2,e] using (ordinary_step p b g valid pf q s h.1).symm
  · intro q s h r hr
    refine ⟨ordinary_inv b g q s h.1 r hr,?_⟩
    rw [← ordinary_step p b g valid pf q s h.1] at hr
    exact (bounded p g hg _ s h.2 r hr).2

noncomputable def experiment (p : Params) (b : W → Blocks) (G : PMF (Blocks → PMF W)) (A : Machine 1) :=
  G.bind fun g => A.runWith (ordinary b g) (paramsWord p) []

end Foundations.EncodedPRFPrefixGame
