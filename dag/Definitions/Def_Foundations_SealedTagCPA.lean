import Definitions.Def_Foundations_SealedTagPRF
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-! Theorem 9.3 privacy. A one-port program independently signs both
left/right messages with a local key and forwards the resulting equal-length
message/tag strings. Its law is that of sealing the chosen side. -/
namespace Foundations.SealedTagCPA
open Cslib SigabaNeo SealedTagHybrid
abbrev P (α : Type) := ProbOracleComp (fun _ : Fin 1 × W => W) α

noncomputable def parse (p : Cipher.Params) (w : W) : Option (W × W) :=
  match decodeArgs 2 w with
  | some [l,r] => if Cipher.IsMsg p l ∧ Cipher.IsMsg p r ∧ l.length=r.length then some (l,r) else none
  | _ => none

theorem lor (p : Cipher.Params) (b : Bool) (w : W) :
    CPACipher.lorPair p b w=(parse p w).map (fun z => if b then z.2 else z.1) := by
  unfold CPACipher.lorPair parse
  rcases h : decodeArgs 2 w with _ | ⟨_ | ⟨l,_ | ⟨r,_ | ⟨v,vs⟩⟩⟩⟩ <;> simp [h]

theorem admitted (p : Cipher.Params) {w l r : W} (h : parse p w=some (l,r)) :
    Cipher.IsMsg p l ∧ Cipher.IsMsg p r ∧ l.length=r.length := by
  unfold parse at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  assumption

noncomputable def handler (p : Cipher.Params) (m : MAC.Params) (M : Impl MAC.sig) (km : W)
    (q : Fin 1 × W) : P W := match parse p q.2 with
  | none => pure []
  | some (l,r) => do
    let tl ← ProbOracleComp.sample (OneAssociatedSemantic.sign m M km l)
    let tr ← ProbOracleComp.sample (OneAssociatedSemantic.sign m M km r)
    ProbOracleComp.query (0,encodeTuple [l++tl,r++tr])

noncomputable def encryptTagged (m : MAC.Params) (M : Impl MAC.sig) (km : W) (enc : W → PMF W) (w : W) :=
  (MAC.sign m M km w).bind (fun t => enc (w++t))

def Fits (p e : Cipher.Params) (m : MAC.Params) (M : Impl MAC.sig) (km : W) (t : ℕ) :=
  ∀ w, Cipher.IsMsg p w → ∀ tag ∈ (MAC.sign m M km w).support, tag.length=t ∧ Cipher.IsMsg e (w++tag)

theorem step (p e : Cipher.Params) (m : MAC.Params) (M : Impl MAC.sig) (km : W) (t : ℕ) (fits : Fits p e m M km t)
    (enc : W → PMF W) (q : Fin 1 × W) (b : Bool) :
    ProbOracleComp.runWith (CPACipher.cpaOracle e enc b) (handler p m M km q) () =
      CPACipher.cpaOracle p (encryptTagged m M km enc) b q () := by
  unfold handler
  cases hp : parse p q.2 with
  | none => simp [ProbOracleComp.runWith_pure,CPACipher.cpaOracle,lor,hp]
  | some z =>
    obtain ⟨l,r⟩ := z
    obtain ⟨hl,hr,he⟩ := admitted p hp
    simp only [ProbOracleComp.runWith_sample_bind,OneAssociatedSemantic.sign_eq,ProbOracleComp.runWith_query]
    unfold CPACipher.cpaOracle
    rw [lor p,hp]
    simp only [Option.map_some,encryptTagged,PMF.map_bind]
    have valid (a c : W) (ha : a ∈ (MAC.sign m M km l).support) (hc : c ∈ (MAC.sign m M km r).support) :
        CPACipher.lorPair e b (encodeTuple [l++a,r++c]) = some (if b then r++c else l++a) := by
      obtain ⟨ha,hl'⟩ := fits l hl a ha
      obtain ⟨hc,hr'⟩ := fits r hr c hc
      simp [CPACipher.lorPair,EtM.decodeArgs_pair,ha,hc,he,hl',hr']
    calc
      _ = (MAC.sign m M km l).bind (fun a => (MAC.sign m M km r).bind fun c => (enc (if b then r++c else l++a)).map (·,())) := by
        apply Probability.PMF.bind_congr_on_support
        intro a ha
        apply Probability.PMF.bind_congr_on_support
        intro c hc
        rw [valid a c ha hc]
      _ = _ := by cases b <;> simp [PMF.bind_const]

noncomputable def reduced (p : Cipher.Params) (m : MAC.Params) (M : Impl MAC.sig) (km : W) (A : Machine 1) :=
  ProbOracleComp.simulate (handler p m M km) (A.machine.runOracle A.time (Cipher.paramsWord p))

theorem simulate {α : Type} (p e : Cipher.Params) (m : MAC.Params) (M : Impl MAC.sig) (km : W) (t : ℕ)
    (fits : Fits p e m M km t) (enc : W → PMF W) (b : Bool) (a : P α) :
    ProbOracleComp.runWith (CPACipher.cpaOracle e enc b) (ProbOracleComp.simulate (handler p m M km) a) () =
      ProbOracleComp.runWith (CPACipher.cpaOracle p (encryptTagged m M km enc) b) a () := by
  induction a using ProbOracleComp.induction with
  | pure w => rfl
  | sample_bind n c ih =>
    rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext ih)
  | query_bind q c ih =>
    rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,ProbOracleComp.runWith_bind,step _ _ _ _ _ _ fits,
      ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    exact congrArg _ (funext fun z => ih z.1)

theorem calls {α : Type} (p : Cipher.Params) (m : MAC.Params) (M : Impl MAC.sig) (km : W) (a : P α)
    (n : ℕ) (h : a.IsQueryBounded n) : (ProbOracleComp.simulate (handler p m M km) a).IsQueryBounded n := by
  induction h with
  | pure => exact .pure _ _
  | liftBind u c n h ih =>
    rcases u with k|q
    · change (ProbOracleComp.simulate _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= c)).IsQueryBounded (n+0)
      rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample]
      simpa only [Nat.zero_add,Nat.add_zero] using OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) ih
    · change (ProbOracleComp.simulate _ ((ProbOracleComp.query q : P W) >>= c)).IsQueryBounded (n+1)
      rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query]
      have hh : (handler p m M km q).IsQueryBounded 1 := by
        unfold handler
        split
        · exact .pure _ _
        · apply OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m:=1)
          intro tl
          apply OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m:=1)
          intro tr
          exact ProbOracleComp.IsQueryBounded.query _
      simpa only [Nat.add_comm 1 n] using OracleComp.IsCostBounded.bind hh ih

theorem machine_law (p e : Cipher.Params) (m : MAC.Params) (M : Impl MAC.sig) (km : W) (t : ℕ) (fits : Fits p e m M km t)
    (enc : W → PMF W) (b : Bool) (A : Machine 1) :
    (reduced p m M km A).IsQueryBounded A.time ∧
      ProbOracleComp.runWith (CPACipher.cpaOracle e enc b) (reduced p m M km A) () =
        A.runWith (CPACipher.cpaOracle p (encryptTagged m M km enc) b) (Cipher.paramsWord p) () := by
  exact ⟨calls _ _ _ _ _ _ (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1,simulate p e m M km t fits enc b _⟩

end Foundations.SealedTagCPA
