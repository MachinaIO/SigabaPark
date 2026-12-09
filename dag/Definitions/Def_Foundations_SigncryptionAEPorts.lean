import Definitions.Def_Foundations_ThresholdGSFlatRelay
import Definitions.Def_Foundations_FDHImageProcessor
import Definitions.Def_Foundations_SigncryptionProtectedAE

/-! # Compiling the protected-AE channels of a signcryption adversary
The private transition machines implement the auxiliary channels on a single
mutable serialized store. The protected channels issue real external calls
and return the replies while preserving the store. This compiler works with
the five-port integrity client and the six-port confidentiality client. -/
namespace Foundations.SigncryptionAEPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM MRoutine EtMR ElGamalM
open GGMHM GlueP NonceRouteWorkspace ROM FDHImageProcessor

def request (B : ℕ) : Prog 42 := frmL 3 B [1] ⨾ frmL 41 (2*B+1) [2,3]
noncomputable def head (B : ℕ) := parser (request B) B
noncomputable def tail (B : ℕ) := idM (4*B+2)
theorem headLaw (B : ℕ) (st q : Word) (hs : st.length≤B) (hq : q.length≤B) :
    (head B).run (encodeTuple [st,q])=PMF.pure (encodeTuple [q,encodeTuple [st]]) := by
  have cf : (request B).CoinFree := SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..)
  rw [head,parse (request B) ⟨⟨lf_frmL ..,lf_frmL ..⟩,cf⟩ _ _ _ hs hq]
  simp only [request,run_seq]
  rw [run_frmL_full 3 B [1] _ (by decide) (by decide) (by intro i hi;simp at hi;subst i;simpa [ld,updApp] using hs),
    run_frmL 41 _ _ _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL]

variable {n k : ℕ}
noncomputable def tapes (M : Fin n → Machine) (B : ℕ) :=
  max (head B).tapes (max (tail B).tapes (Finset.univ.sup (fun j => (M j).tapes)))
noncomputable def pad (M : Fin n → Machine) (B : ℕ) := HashSignS.padM (tapes M B)
theorem fitsHead (M : Fin n → Machine) (B : ℕ) : (head B).tapes≤(pad M B).tapes := le_max_left ..
theorem fitsTail (M : Fin n → Machine) (B : ℕ) : (tail B).tapes≤(pad M B).tapes :=
  (le_max_left ..).trans (le_max_right ..)
theorem fitsLoc (M : Fin n → Machine) (B : ℕ) (j : Fin n) : (M j).tapes≤(pad M B).tapes :=
  (Finset.le_sup (f:=fun i => (M i).tapes) (Finset.mem_univ j)).trans
    ((le_max_right ..).trans (le_max_right ..))

noncomputable def area (M : Fin n → Machine) (B : ℕ) (j : Fin n) :=
  4*nn (carrier B)+4+(head B).cost+(tail B).cost+(M j).cost
noncomputable def ports (route : Fin n → Option (Fin k)) (M : Fin n → Machine) (B T L : ℕ) (j : Fin n) :=
  match route j with
  | some o => ExchangeRoutine.routine (carrier B) o (pad M B) (head B) (tail B)
      (fitsHead ..) (fitsTail ..) T L (area M B j) false
  | none => LocalRoutine.routine (carrier B) k (pad M B) (M j) (fitsLoc ..) T (area M B j) false

abbrev Step (n : ℕ) := Fin n → Word → Word → PMF (Word × Word)
noncomputable def joint {U : Type} (route : Fin n → Option (Fin k)) (localStep : Step n)
    (O : Fin k × Word → StateT U PMF Word) (q : Fin n × Word) (s : Word × U) : PMF (Word × Word × U) :=
  match route q.1 with
  | some o => (O (o,q.2) s.2).map fun r => (r.1,s.1,r.2)
  | none => (localStep q.1 q.2 s.1).map fun r => (r.1,r.2,s.2)

def Bound (D : Step n) (T S L : ℕ) := ∀ j q st,q.length≤T → st.length≤S →
  ∀ r∈(D j q st).support,r.1.length≤L ∧ r.2.length≤S
def Realizes (route : Fin n → Option (Fin k)) (M : Fin n → Machine) (D : Step n) (T S : ℕ) :=
  ∀ j,route j=none → ∀ q st : Word,q.length≤T → st.length≤S →
    (M j).run (encodeTuple [st,q])=(D j q st).map (fun r => encodeTuple [r.1,r.2])

theorem physicalAt {U : Type} (route : Fin n → Option (Fin k)) (M : Fin n → Machine) (D : Step n)
    (O : Fin k × Word → StateT U PMF Word) (T S L : ℕ)
    (capO : ∀ q u,∀ r∈(O q u).support,r.1.length≤L)
    (j : Fin n) (q st : Word) (hq : q.length≤T) (hs : st.length≤S)
    (real : route j=none → (M j).run (encodeTuple [st,q])=(D j q st).map (fun r => encodeTuple [r.1,r.2]))
    (bounded : ∀ r∈(D j q st).support,r.1.length≤L ∧ r.2.length≤S) :
    let B := T+S+L+1
    Relay.FwdRuns O (ports route M B T L j) (Inline.layout q [] st) (fun u =>
      (joint route D O (j,q) (st,u)).map fun z => (Inline.layout q z.1 z.2.1,z.2.2)) := by
  intro B
  let C := carrier B
  have big : 6*B+5≤nn C := by rw [show nn C=nn (carrier 0)+4096*B from width_eq B];dsimp [B];omega
  have sb : st.length≤B := by dsimp [B];omega
  have qb : q.length≤B := by dsimp [B];omega
  have x : q.take (T+1)=q := List.take_of_length_le (by omega)
  have room : 4*nn C+4≤area M B j := by dsimp [area,C];omega
  have inp : (LocalRoutine.input false st (q.take (T+1))).length≤area M B j := by
    rw [x];simp [LocalRoutine.input,GGM.length_encodeTuple'];omega
  cases hj : route j with
  | none =>
    have hw := real hj
    have z := LocalRoutine.runs_step C O (pad M B) (M j) (fitsLoc ..) T (area M B j) q st
      (by dsimp [B] at big;omega) (by omega) (by omega)
      (by have := (M j).time_le_cost;unfold area;omega) inp (D j q st)
      (by simpa [LocalRoutine.input,x] using hw) (by intro r hr;obtain ⟨a,b⟩ := bounded r hr;dsimp [B] at big;exact ⟨by omega,by omega⟩)
    simpa [ports,joint,hj,PMF.map_comp,Function.comp_def] using z
  | some o =>
    let F := fun (_ : Unit) (a : Word) => PMF.pure (a.take L,st)
    have lim : CommitQuery.limit C L=L := Nat.min_eq_left (by dsimp [B] at big;omega)
    have z := ThresholdHostedBatch.transaction C O o (pad M B) (head B) (tail B) (fitsHead ..) (fitsTail ..)
      T L (area M B j) q st (by dsimp [B] at big;omega) (by omega) room
      (by have := (head B).time_le_cost;unfold area;omega) (by have := (tail B).time_le_cost;unfold area;omega)
      inp (PMF.pure ()) (fun _ => q) (fun _ => encodeTuple [st]) F
      (by simp [LocalRoutine.input,x,headLaw B st q sb qb])
      (by intro _ _;simp [GGM.length_encodeTuple'];omega)
      (by intro _ _ a;rw [lim];simp only [F,PMF.pure_map,tail];apply run_idM
          simp [GGM.length_encodeTuple',MultiTapeTM.length_frame];have := List.length_take_le L a;dsimp [B];omega)
      (by intro _ _ a r hr;rw [PMF.mem_support_pure_iff] at hr;subst r
          have := List.length_take_le L a;dsimp [B] at big;exact ⟨by dsimp;omega,by dsimp;omega⟩)
    unfold ports;rw [hj]
    convert z using 1
    funext u
    simp only [joint,hj,PMF.map_comp,PMF.pure_bind,F,PMF.pure_map,Function.comp_def,←PMF.bind_pure_comp]
    simp only [PMF.bind_bind,PMF.pure_bind]
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    simp [List.take_of_length_le (capO _ _ r hr)]

theorem physical {U : Type} (route : Fin n → Option (Fin k)) (M : Fin n → Machine) (D : Step n)
    (O : Fin k × Word → StateT U PMF Word) (T S L : ℕ)
    (real : Realizes route M D T S) (bounded : Bound D T S L)
    (capO : ∀ q u,∀ r∈(O q u).support,r.1.length≤L)
    (j : Fin n) (q st : Word) (hq : q.length≤T) (hs : st.length≤S) :
    let B := T+S+L+1
    Relay.FwdRuns O (ports route M B T L j) (Inline.layout q [] st) (fun u =>
      (joint route D O (j,q) (st,u)).map fun z => (Inline.layout q z.1 z.2.1,z.2.2)) :=
  physicalAt route M D O T S L capO j q st hq hs (fun hj => real j hj q st hq hs)
    (bounded j q st hq hs)

noncomputable def machine (route : Fin n → Option (Fin k)) (M : Fin n → Machine)
    (S L : ℕ) (A : Machine n) (input initial : Word) :=
  let B := A.time+S+L+1
  let H := ports route M B A.time L
  InlineFwd.fwdMachine (m:=42+mTapes (pad M B)) H (A.fixInput input) initial (∑ j,(H j).time) L

theorem run {U : Type} (route : Fin n → Option (Fin k)) (M : Fin n → Machine) (D : Step n)
    (O : Fin k × Word → StateT U PMF Word) (S L : ℕ) (A : Machine n) (input initial outer : Word) (u : U)
    (hi : initial.length≤S) (real : Realizes route M D A.time S) (bounded : Bound D A.time S L)
    (capO : ∀ q v,∀ r∈(O q v).support,r.1.length≤L) :
    (machine route M S L A input initial).runWith O outer u =
    (A.runWith (joint route D O) input (initial,u)).map (fun z => (z.1,z.2.2)) := by
  let B := A.time+S+L+1
  let H := ports route M B A.time L
  rw [machine,InlineFwd.runWith_fwdMachine H (A.fixInput input) initial _ L O (id : Word → Word) (fun st => st.length≤S) (joint route D O)
    (fun j => Finset.single_le_sum (fun a _ => Nat.zero_le ((H a).time)) (Finset.mem_univ j))
    (fun j q st hq hs => physical route M D O A.time S L real bounded capO j q st hq hs)
    (by
      intro j q st v hq hs r hr
      unfold joint at hr
      split at hr
      · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr;exact ⟨hs,capO _ _ w hw⟩
      · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        obtain ⟨a,b⟩ := bounded j q st hq hs w hw;exact ⟨b,a⟩)
    initial hi rfl,Machine.runWith_fixInput]
end Foundations.SigncryptionAEPorts
