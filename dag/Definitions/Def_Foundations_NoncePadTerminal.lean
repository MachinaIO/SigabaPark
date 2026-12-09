import Definitions.Def_Foundations_NoncePadSigning

/-! # Terminal replay detection and tag comparison for nonce-pad forgery
A final candidate may use a previously signed nonce; only an exact submitted
triple is excluded. A fresh candidate is checked against the real pad backend. -/
namespace Foundations.NoncePadTerminal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open NonceWordFilter (W Signed)
def packet (z : NonceMAC.Triple) := encodeTuple [z.1,z.2.1,z.2.2]
theorem member (z : NonceMAC.Triple) (s : Signed) : packet z ∈ s.map packet ↔ z∈s := by
  constructor
  · intro h
    obtain ⟨v,hv,e⟩ := List.mem_map.mp h
    have eq := encodeTuple_injective e
    rcases z with ⟨m,t,n⟩;rcases v with ⟨a,b,c⟩
    change [a,b,c]=[m,t,n] at eq
    simp only [List.cons.injEq,and_true] at eq
    simpa [eq.1,eq.2.1,eq.2.2] using hv
  · exact fun h => List.mem_map.mpr ⟨z,h,rfl⟩

noncomputable def scan (C T : ℕ) := parseM [9,10] (NonceHistoryTape.scan (C+1) T) (C+1) (4*C+2)
theorem scan_law (C T : ℕ) (q : W) (xs : List W) (hq : q.length≤C) (hl : (encodeTuple xs).length≤C)
    (ht : xs.length≤T) (hw : ∀ x ∈ xs,x.length≤C) :
    (scan C T).cost≤KM*(4*C+2+2*(8*(C+1)+2)+(NonceHistoryTape.scan (C+1) T).pcount+2)^2 ∧
    (scan C T).run (encodeTuple [q,encodeTuple xs])=PMF.pure [decide (q∈xs)] := by
  refine ⟨cost_parseM_le _ (NonceHistoryTape.flags ..).1 _ _,?_⟩
  rw [scan,run_parseM _ (by unfold Reserved;decide) _ (NonceHistoryTape.flags ..).1 (NonceHistoryTape.flags ..).2 _ _ _ rfl
    (by intro v hv;simp at hv;rcases hv with rfl|rfl <;> omega) (by rw [PRFMAC.length_two];omega)]
  exact congrArg PMF.pure (NonceHistoryTape.scan_run _ _ q xs _ (by simp [ld,updApp]) (by simp [ld,updApp])
    (by simp [ld,updApp]) ht (fun x hx => Nat.lt_succ_of_le (hw x hx)))

def cap (q : W) (xs : List W) := q.length+(encodeTuple xs).length+(xs.map List.length).sum
noncomputable def check (O : Fin 1 × W → StateT (Option W × Unit) PMF W) (k : W)
    (p : NonceMAC.Params) (s : Signed) (q : W) : PMF Bool := do
  let xs := s.map packet
  let b ← (scan (cap q xs) xs.length).run (encodeTuple [q,encodeTuple xs])
  if b=[true] then return false
  else match decodeArgs 3 q with
    | some [m,t,v] => if NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v then
        (O (0,v++m) (some k,())).map (fun z => decide (z.1=t)) else return false
    | _ => return false

theorem exact_check (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (F : Impl PRF.sig) (wf : PRF.WellFormed f F) (k j q : W) (hk : k.length=h) (hj : j.length=f.keyLen) (s : Signed) :
    let p := NonceTagSecurity.base bits h f lens
    let m := NonceTagMachine.params p f
    let I := NonceTagMachine.system p f h eps H F
    let O := CWR.ORf p f h eps H (PRF.evalOracle f.inLen (PRF.eval f F j))
    check O k m s q=NonceMAC.forgeryWins m I (k++j) s q := by
  let p := NonceTagSecurity.base bits h f lens
  let m := NonceTagMachine.params p f
  let xs := s.map packet
  have bounds (z : W) (hz : z∈xs) : z.length≤cap q xs := by
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) z.length (List.mem_map.mpr ⟨z,hz,rfl⟩ : z.length∈xs.map List.length)
    unfold cap;omega
  dsimp only
  unfold check NonceMAC.forgeryWins
  simp only [Bind.bind]
  rw [(scan_law (cap q xs) xs.length q xs (by unfold cap;omega) (by unfold cap;omega) le_rfl bounds).2,PMF.pure_bind]
  cases eq : decodeArgs 3 q with
  | none => by_cases h : q∈xs <;> simp [h,xs] at *
  | some ls =>
    rcases ls with _|⟨a,_|⟨t,_|⟨v,_|⟨u,rest⟩⟩⟩⟩ <;> try (split <;> rfl)
    have wire : q=packet (a,t,v) := (EtM.decodeArgs_some eq).2.symm
    have mem : q∈xs ↔ (a,t,v)∈s := wire ▸ member _ _
    by_cases used : (a,t,v)∈s
    · simp [mem.mpr used,used]
    · simp only [decide_eq_false (mt mem.mp used),List.cons.injEq,Bool.false_eq_true,and_self,
        Bool.false_eq_true,ite_false,used,not_false_eq_true,and_true]
      by_cases ok : NonceMAC.IsMsg m a ∧ NonceMAC.IsNonce m v
      · rw [if_pos ok,if_pos ok,NoncePadSigning.signs bits h f lens eps H F wf k j a v hk hj ok.1 ok.2,PMF.map_comp,
          NonceTagMachine.verify_law _ _ _ _ _ _ _ _ _ _ (by simp [p,NonceTagSecurity.base,hk,hj]) ok.1 ok.2]
        rfl
      · rw [if_neg ok,if_neg ok];rfl
end Foundations.NoncePadTerminal
