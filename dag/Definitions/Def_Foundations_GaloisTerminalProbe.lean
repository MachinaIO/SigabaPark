import Definitions.Def_Foundations_GaloisUsedBlock

/-! Append one private encryption probe after the adversary has committed
to its attempt. For a fresh IV the appended probe uses that IV and different
associated data. For an old IV a filler probe can preserve the previous row. -/
namespace Foundations.GaloisTerminalProbe
open SigabaNeo Cslib Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteField GaloisBlockQueries
open GaloisHashedIV GaloisVariableTranscript GaloisLaneCoupling GaloisLaneSecurity GaloisUsedVerification
open GaloisAdaptiveDomains
def extra (x : Input) : Packet :=
  ⟨⟨if x.ad=[] then [0] else [],[],by split <;> decide,by decide⟩,by change (0+15)/16≤2^32-2;decide⟩
noncomputable def choose {t L : ℕ} (send : History t → Try t) (fill : History t → NonceBytes) (l : History t) : Request L :=
  let z := send l
  (if (l.lookup z.1).isSome then fill l else z.1,⟨extra z.2.1,by change (0+15)/16≤L;omega⟩)
noncomputable def augment {t L : ℕ} (Q : ℕ) (ask : Policy t L) (send : History t → Try t) (fill : History t → NonceBytes) : Policy t L :=
  fun l => if l.length<Q then ask l else pure (choose send fill l)

theorem append_round {t L : ℕ} (Q n : ℕ) (ask : Policy t L) (send : History t → Try t)
    (fill : History t → NonceBytes) (serve : Source t) (l : History t) (eq : l.length+n=Q) :
    full (augment Q ask send fill) serve (n+1) l=
    (full ask serve n l).bind (fun h =>
      let z := choose (L:=L) send fill h
      (serve z.1 z.2.val).map fun y => (z.1,y)::h) := by
  induction n generalizing l with
  | zero =>
    simp only [Nat.add_zero] at eq
    simp [full,augment,eq,ProbComp.eval_pure,PMF.bind_pure_comp]
    rfl
  | succ n ih =>
    have lt : l.length<Q := by omega
    simp only [full,augment,lt,ite_true,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext req
    rcases req with ⟨v,p⟩
    apply congrArg (PMF.bind _)
    funext val
    exact ih _ (by simp;omega)

noncomputable def allowed {t : ℕ} (M : ℕ) (l : History t) (z : Try t) :=
  blocks z.2.1≤M ∧ ∀ old a,l.lookup z.1=some (old,a) → old≠z.2.1 ∧ blocks old≤M
noncomputable def output (t u : ℕ) (hw : t+u=128) (g : Bits → Bits) (v : NonceBytes) (x : Input) :=
  GaloisVariableRound.answer t u hw (bits.symm (g zeroBits)) (initial (bits.symm (g zeroBits)) v) (extra x) (bits.symm ∘ g)

theorem probe_diff (t u : ℕ) (hw : t+u=128) (g : Bits → Bits) (v : NonceBytes) (x : Input) :
    (output t u hw g v x).1≠x ∧ blocks (output t u hw g v x).1≤1 := by
  constructor
  · intro eq
    have e := congrArg Input.ad eq
    change (if x.ad=[] then [0] else [])=x.ad at e
    split at e <;> simp_all
  · simp [output,GaloisVariableRound.answer,GaloisFreshStream.answer,GaloisFreshStream.ciphertext,
      GaloisFreshStream.pack,extra,blocks];split <;> decide

theorem cover {t L : ℕ} (u : ℕ) (hw : t+u=128) (g : Bits → Bits) (send : History t → Try t)
    (fill : History t → NonceBytes) (M : ℕ) (pos : 1≤M) (l : History t) :
    let z := send l
    let v := (choose (L:=L) send fill l).1
    let row := output t u hw g v z.2.1
    allowed M l z ∧ actualTag t u hw g z.1 z.2.1=z.2.2 →
      GaloisUsedBlock.accept t u hw M g ((v,row)::l) z := by
  intro z v row ok
  obtain ⟨⟨size,valid⟩,tag⟩ := ok
  by_cases same : z.1=v
  · have h := probe_diff t u hw g v z.2.1
    exact ⟨row.1,row.2,by simp [List.lookup_cons,same],h.1,max_le (h.2.trans pos) size,tag⟩
  · have yes : (l.lookup z.1).isSome := by
      by_contra! no
      have eq : v=z.1 := by simp [v,choose,z,no]
      exact same eq.symm
    obtain ⟨⟨old,a⟩,hit⟩ := Option.isSome_iff_exists.mp yes
    have oldValid := valid old a hit
    exact ⟨old,a,by simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr same] using hit,oldValid.1,max_le oldValid.2 size,tag⟩
end Foundations.GaloisTerminalProbe
