import Definitions.Def_Foundations_Cipher_Perfect
import Definitions.Def_Foundations_CipherWordTest
import Definitions.Def_Foundations_DH_Machines
import SigabaNeoStd.Machines.Prog.DetX

/-! Theorem 2.12 needs a condition on intermediate lengths in the variable-length
single-challenge game. This three-message permutation cipher masks a one-bit
message with a fresh key and then interchanges the empty word and the word [true].
The two named plaintexts have equal length. Both intermediate ciphertexts are legal.
All three algorithms use a fixed six-row program irrespective of the security level. -/
namespace Foundations.NestedCipherExample
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Cslib.Probability.PMF Turing

def params (bits : ℕ) : Cipher.Params := ⟨bits,1,{0,1}⟩
def twist : List Bool → List Bool
  | [] => [true]
  | [true] => []
  | w => w
def pad (k : Bool) := List.map (fun b : Bool => b ^^ k)
def enc (k : Bool) (m : List Bool) := twist (pad k m)
def dec (k : Bool) (c : List Bool) := pad k (twist c)
def alphabet : List (List Bool) := [[],[false],[true]]
def rows (op : Bool → List Bool → List Bool) :=
  [false,true].flatMap fun k => alphabet.map fun m => (encodeTuple [[k],m],op k m)
def prog (h : ℕ) (op : Bool → List Bool → List Bool) : Prog 4 :=
  NumberKit.dropN 0 h ⨾ lookupP 0 1 2 3 (rows op) []

noncomputable def mach (h : ℕ) (op : Bool → List Bool → List Bool) :=
  (XProg.prog (prog h op)).toMachineT 0 3 (h+6)

theorem cf (h : ℕ) (op : Bool → List Bool → List Bool) : (prog h op).CoinFree := by
  have a := NumberKit.coinFree_dropN (k := 4) 0 h
  have b := coinFree_lookupP (d := (0 : Fin 4)) (sc := 1) (f := 2) (o := 3) (rows op) []
  simp only [prog,CoinFree,coinFreeB,Bool.and_eq_true] at *
  exact ⟨a,b⟩

theorem legal {l : ℕ} {m : List Bool} :
    Cipher.IsMsg (params l) m ↔ m=[] ∨ m=[false] ∨ m=[true] := by
  cases m with
  | nil => simp [Cipher.IsMsg,params,HasLen]
  | cons b bs => cases bs with
    | nil => cases b <;> simp [Cipher.IsMsg,params,HasLen]
    | cons b' bs => simp [Cipher.IsMsg,params,HasLen]

theorem run (h : List Bool) (op : Bool → List Bool → List Bool) (k : Bool) (m : List Bool)
    (hl : m=[] ∨ m=[false] ∨ m=[true]) :
    (mach h.length op).run (h++encodeTuple [[k],m]) = PMF.pure (op k m) := by
  have hw : (prog h.length op).WF := ⟨NumberKit.wf_dropN ..,wf_lookupP _ _⟩
  have H : (h++encodeTuple [[k],m]).length ≤ h.length+6 := by
    rw [List.length_append]; apply Nat.add_le_add_left
    rcases hl with rfl|rfl|rfl <;> cases k <;> decide
  rw [mach,XProg.run_toMachineT (.prog (prog h.length op)) hw _ _ _ _ H,Kit.law_eq_run_flat_of_coinFree (.prog (prog h.length op)) (cf h.length op),PMF.pure_map]
  change PMF.pure (Prog.run (prog h.length op) (inputStore 0 _) 3) = _
  simp only [prog,run_seq,NumberKit.run_dropN,run_lookupP (by decide : (0:Fin 4) ≠ 1)
    (by decide : (0:Fin 4) ≠ 2) (by decide : (1:Fin 4) ≠ 2) (by decide : (3:Fin 4) ≠ 1)
    (by decide : (3:Fin 4) ≠ 2)]
  simp [inputStore]
  rcases hl with rfl|rfl|rfl <;> cases k <;> rfl

def header (l : ℕ) := MultiTapeTM.frame (Cipher.paramsWord (params l))
def operation (a : Cipher.Alg) (k : Bool) (m : List Bool) :=
  encodeTuple [if a=Cipher.Alg.enc then enc k m else dec k m]

noncomputable def impl (l : ℕ) : Impl Cipher.sig where
  machine a := mach (header l).length (operation a)
  deterministic a _ := XProg.deterministic_toMachineT (.prog (prog (header l).length (operation a))) (XProg.coinFree_prog (cf ..)) _ _ _

theorem call (l : ℕ) (k : Bool) (m : List Bool) (hm : Cipher.IsMsg (params l) m)
    (a : Cipher.Alg) :
    out1 (impl l) a (Cipher.paramsWord (params l)) [[k],m] =
      PMF.pure (if a=Cipher.Alg.enc then enc k m else dec k m) := by
  rw [Glue.out1_eq_map _ _ (by fin_cases a <;> decide)]
  change ((mach _ _).run (header l ++ encodeTuple [[k],m])).map _ = _
  rw [run _ _ _ _ (legal.mp hm),PMF.pure_map,operation,PRFMAC.dec1_encodeTuple_single]

theorem enc_law (l : ℕ) (k : Bool) (m : List Bool) (hm : Cipher.IsMsg (params l) m) :
    Cipher.enc (params l) (impl l) [k] m = PMF.pure (enc k m) := by
  simpa [Cipher.enc] using call l k m hm Cipher.Alg.enc

theorem correct (l : ℕ) : Cipher.Correct (params l) (impl l) := by
  intro k m hk hm
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hk
  rw [Cipher.decryptLaw,enc_law _ _ _ hm,PMF.pure_bind,Cipher.dec]
  have hl : Cipher.IsMsg (params l) (enc b m) := by
    apply legal.mpr
    rcases legal.mp hm with rfl|rfl|rfl <;> cases b <;> decide
  rw [call _ _ _ hl]
  have e : dec b (enc b m) = m := by rcases legal.mp hm with rfl|rfl|rfl <;> cases b <;> decide
  simp [Cipher.Alg.dec,Cipher.Alg.enc,e]

def evalOne : (Fin 1 → Bool) ≃ Bool where
  toFun f := f 0
  invFun b := fun _ => b
  left_inv f := by funext i; have : i=0 := Subsingleton.elim _ _; subst i; rfl
  right_inv _ := rfl

theorem fairKey : uniformWord 1 = (uniformOfFintype Bool).map (fun b => [b]) := by
  change (uniformOfFintype (Fin 1 → Bool)).map List.ofFn = _
  rw [← uniformOfFintype_map_equiv evalOne,PMF.map_comp]
  rfl

theorem law (l : ℕ) (m : List Bool) (hm : Cipher.IsMsg (params l) m) :
    Cipher.cipherLaw (params l) (impl l) m = (uniformOfFintype Bool).map (fun b => enc b m) := by
  rw [Cipher.cipherLaw,show (params l).keyLen=1 from rfl,fairKey,PMF.bind_map]
  exact congrArg _ (funext fun k => enc_law l k m hm)

theorem same (l : ℕ) (m n : List Bool) (hm : Cipher.IsMsg (params l) m)
    (hn : Cipher.IsMsg (params l) n) (hl : m.length=n.length) :
    Cipher.cipherLaw (params l) (impl l) m = Cipher.cipherLaw (params l) (impl l) n := by
  rw [law _ _ hm,law _ _ hn]
  ext c
  rcases legal.mp hm with rfl|rfl|rfl <;> rcases legal.mp hn with rfl|rfl|rfl <;>
    simp_all [PMF.map_apply,tsum_bool,enc,twist,pad,add_comm] <;> split_ifs <;> rfl

theorem secure (l : ℕ) : Cipher.SemanticallySecure (params l) (impl l) := by
  let p := params l
  let I := impl l
  intro A
  have e : Cipher.ssExp p I false A = Cipher.ssExp p I true A := by
    unfold Cipher.ssExp Machine.runWith
    refine OneShot.bind_runWith_oneShot (uniformWord p.keyLen) (fun b k => Cipher.ssOracle p I b k)
      (fun b k q => by simp [Cipher.ssOracle]) (fun q => ?_) _
    rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
    · exact Or.inl fun b k => by simp [Cipher.ssOracle,hq]
    · exact Or.inl fun b k => by simp [Cipher.ssOracle,hq]
    · exact Or.inl fun b k => by simp [Cipher.ssOracle,hq]
    · by_cases hv : Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧ m₀.length = m₁.length
      · exact Or.inr ⟨fun b k => Cipher.enc p I k (if b then m₁ else m₀),
          fun b k => by simp [Cipher.ssOracle,hq,hv],same l _ _ hv.1 hv.2.1 hv.2.2⟩
      · exact Or.inl fun b k => by simp [Cipher.ssOracle,hq,hv]
    · exact Or.inl fun b k => by simp [Cipher.ssOracle,hq]
  change IndistBits l A.cost (outputsOne (Cipher.ssExp p I false A)) (outputsOne (Cipher.ssExp p I true A))
  simp [IndistBits,e]

/-- The final ciphertext is [true] exactly when the inner ciphertext was empty. -/
def recover (k : Bool) (c : List Bool) : List Bool := [k ^^ decide (c=[true])]
noncomputable def observer := mach 0 recover
noncomputable def view (l : ℕ) (b : Bool) :=
  (uniformWord 1).bind fun k => (uniformWord 1).bind fun j =>
    (Cipher.enc (params l) (impl l) k [b]).bind fun v =>
      (Cipher.enc (params l) (impl l) j v).map fun c => encodeTuple [k,c]

theorem obs_law (k : Bool) (v : List Bool) (hv : v=[] ∨ v=[false] ∨ v=[true]) :
    observer.run (encodeTuple [[k],v]) = PMF.pure (recover k v) :=
  run [] recover k v hv

theorem obs_nested (k j b : Bool) :
    observer.run (encodeTuple [[k],enc j (enc k [b])]) = PMF.pure [b] := by
  have hv : enc j (enc k [b])=[] ∨ enc j (enc k [b])=[false] ∨ enc j (enc k [b])=[true] := by
    cases k <;> cases j <;> cases b <;> decide
  have hb : recover k (enc j (enc k [b])) = [b] := by cases k <;> cases j <;> cases b <;> rfl
  exact (obs_law k _ hv).trans (congrArg PMF.pure hb)

theorem distinguishes (l : ℕ) (b : Bool) :
    (view l b).bind observer.run = PMF.pure [b] := by
  have E (k j : Bool) : ((Cipher.enc (params l) (impl l) [k] [b]).bind fun v =>
      (Cipher.enc (params l) (impl l) [j] v).bind fun c => observer.run (encodeTuple [[k],c])) =
      PMF.pure [b] := by
    have hm : Cipher.IsMsg (params l) [b] := legal.mpr (by cases b <;> simp)
    have hm' : Cipher.IsMsg (params l) (enc k [b]) := legal.mpr (by cases k <;> cases b <;> decide)
    rw [enc_law _ _ _ hm,PMF.pure_bind,enc_law _ _ _ hm',PMF.pure_bind]
    exact obs_nested k j b
  unfold view
  simp only [fairKey,PMF.bind_map,PMF.bind_bind,Function.comp_def,E,PMF.bind_const]

theorem observer_cost : observer.cost ≤ 100000000000000 := by
  rw [observer,mach,XProg.cost_toMachineT,XProg.card_state]
  decide

end Foundations.NestedCipherExample
