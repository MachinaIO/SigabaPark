import Definitions.Def_Foundations_MerklePrefixCoins

/-! # From a random prefix table to the actual indexed-signature forger

Every internal prefix is addressed by its padded path. The random-function
experiment samples its prefix table before the adaptive attack. Its success
on depth-d transcripts with distinct nonce/message assignments is charged to
the concrete indexed-signature challenger and its logged signing queries. -/
namespace Foundations.MerklePrefixGame
open Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleTreeOracle MerkleTreePlantedNode
open MerkleTranscriptAtom MerkleSlotKeys MerkleIndexedForger MerkleSlotExperiment MerkleSlotExtraction
open MerklePrefixCoins (atomGame nodes rootIndex)
variable {I K S W C Coins α : Type} [DecidableEq I]

def address (d : ℕ) (v : List I) (j : Fin d) := v[j.val]?

theorem addresses (d : ℕ) {v u : List I} (hv : v.length≤d) (hu : u.length≤d)
    (h : address d v = address d u) : v=u := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<d
  · exact congrFun h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (l:=v) (by omega),List.getElem?_eq_none (l:=u) (by omega)]

theorem depthTouched (p v : List I) : ∀ u∈touched v p,u.length<v.length+p.length := by
  induction p generalizing v with
  | nil => simp [touched]
  | cons i xs ih =>
    intro u hu
    simp only [touched,List.mem_cons] at hu
    rcases hu with rfl|hh
    · simp
    · have h := ih (v++[i]) u hh
      simp at h ⊢;omega

theorem aligned (keys : ℕ → K × S) (serial : K → W) (sign : S → I → W → C)
    (A : ProbOracleComp (SignReply I W K C) α) (past : Log I W) :
    (ProbOracleComp.runWith (honest keys serial sign) (record A past) (order past)).map Prod.fst =
      ProbOracleComp.runWith (logger (bySlot keys serial sign)) A past := by
  induction A using ProbOracleComp.induction generalizing past with
  | pure a =>
    rw [show record (pure a) past = pure (a,past) from record.eq_1 ..]
    simp [ProbOracleComp.runWith_pure]
  | sample_bind n k ih =>
    change (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => record (k i) past) _).map _ = _
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih]
  | query_bind q k ih =>
    change (ProbOracleComp.runWith _ (ProbOracleComp.query q >>= fun a => record (k a) (past++[(q.2,q.1)])) _).map _ = _
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,honest,logger,PMF.pure_bind]
    simpa only [bySlot,order,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      ih (signPath (fun v => keys ((order past ++ touched [] q.2).idxOf v)) serial sign q.1 [] q.2) (past++[(q.2,q.1)])

def attach (A : Attacker I K W C) (pk : K) := (fun a => (pk,a)) <$> A pk
def accepts (serial : K → W) (verify : K → I → W → C → Prop) (d Q : ℕ)
    (o : (K × Forgery I K W C) × Log I W) :=
  let (pk,a) := o.1
  let (m,p,cs,last) := a
  let l := o.2
  l.length≤Q ∧ (∀ e∈l,e.1.length=d) ∧ p.length=d ∧ (∀ e∈l,e.2≠m) ∧
    check serial verify m pk p cs last ∧ (∀ e∈l,∀ e'∈l,e.1=e'.1 → e.2=e'.2)

variable [Fintype Coins] [Nonempty Coins] [Fintype I]
noncomputable def eager (gen : Coins → K × S) (serial : K → W) (sign : S → I → W → C)
    (d : ℕ) (A : Attacker I K W C) :=
  (uniformOfFintype ((Fin d → Option I) → Coins)).bind fun t =>
    atomGame (fun v => gen (t (address d v))) serial sign (attach A)

noncomputable def slots (gen : Coins → K × S) (fallback : K × S) (serial : K → W)
    (sign : S → I → W → C) (N : ℕ) (A : Attacker I K W C) :=
  (uniformOfFintype (Fin N → Coins)).bind fun t =>
    let keys := pool gen fallback t
    ProbOracleComp.runWith (logger (bySlot keys serial sign)) (attach A (keys 0).1) []

private theorem decideCongr {p q : Prop} {a : Decidable p} {b : Decidable q} (h : p ↔ q) : @decide p a = @decide q b := by
  cases a <;> cases b <;> simp_all

theorem slotLaw (gen : Coins → K × S) (fallback : K × S) (serial : K → W) (sign : S → I → W → C)
    (d Q : ℕ) (verify : K → I → W → C → Prop) (A : Attacker I K W C) :
    (slots gen fallback serial sign (Q*d) A).map (test (accepts serial verify d Q)) =
    (honestViews gen fallback (Q*d) serial sign A).map (test (good serial verify d Q)) := by
  classical
  simp only [slots,honestViews,PMF.map_bind]
  apply bind_congr_on_support
  intro t _
  let keys := pool gen fallback t
  rw [attach,ProbOracleComp.runWith_map,← aligned keys serial sign (A (keys 0).1) []]
  simp only [PMF.map_comp]
  apply map_congr_on_support
  intro z _
  simp only [Function.comp_apply,test,decide_eq_decide,accepts,good,view,node,Prod.map, id_eq]
  apply decideCongr
  rw [rootIndex z.1.2]

theorem security (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I → W → C)
    (verify : K → I → W → C → Prop) (A : Attacker I K W C) :
    ((eager gen serial sign d A).map (test (accepts serial verify d Q))) true ≤
      (Q*d : ℕ) * (MerkleIndexedGame.signatureGame gen fallback (Q*d) serial sign verify A) true := by
  classical
  apply le_trans _ (MerkleIndexedGame.security gen fallback d Q hd serial hinj sign verify A)
  rw [← slotLaw gen fallback serial sign d Q verify A]
  apply le_of_eq
  simp only [PMF.map_apply]
  congr 1
  funext z
  by_cases h : accepts serial verify d Q z
  · simp only [test,h,decide_true,ite_true]
    have depth := h.2.1
    have cap := (order_length z.2 d depth).le.trans (Nat.mul_le_mul_right d h.1)
    apply MerklePrefixCoins.mixture _ gen fallback serial sign (attach A) z.2 z.1 cap
    have small (v : List I) (hv : v∈nodes z.2) : v.length≤d := by
      simp only [nodes,Finset.mem_insert,List.mem_toFinset] at hv
      rcases hv with rfl|hh
      · simp
      · obtain ⟨e,he,ht⟩ := List.mem_flatMap.mp hh
        simpa [depth e he] using (depthTouched e.1 [] v ht).le
    exact fun v hv u hu eq => addresses d (small v hv) (small u hu) eq
  · simp [test,h]

end Foundations.MerklePrefixGame
