import Definitions.Def_Foundations_GlueP
import Definitions.Def_Foundations_ROM

/-! # Persistent bounded lazy-table tape for Fiat–Shamir reductions in the ROM
A single invocation scans a framed list for the first matching key. On a hit
the original table is returned byte for byte. On a miss the machine prepends a
freshly sampled entry and returns its challenge. The clock includes the scan and
the serialization of both the challenge and the updated table. -/
namespace Foundations.FSCacheTape
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP ROM
open Turing

def tagged (T : Table) : GGM.VTable := T.map fun e => (e.1,false,e.2)
def wire (T : Table) : Word := encodeTuple ((tagged T).map GGM.encE)
def bound (n : ℕ) := 32*(n+1)

theorem lookup (T : Table) (x : Word) :
    GGM.lookV (tagged T) x = (T.lookup x).map (false,·) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    obtain ⟨u,v⟩ := e
    by_cases eq : u=x
    · simp [eq,tagged,GGM.lookV,List.find?_cons,List.lookup]
    · simpa [tagged,GGM.lookV,List.find?_cons,List.lookup,eq,show (x==u)=false from beq_eq_false_iff_ne.mpr (Ne.symm eq)] using ih

def insertP (B : ℕ) : Prog 42 :=
  .prim (.copy 2 38) ⨾ .prim (.snoc 3 false) ⨾ frmL 4 B [10,3,2] ⨾
  frmL 5 B [4] ⨾ mvL 5 1 B ⨾ frmL 41 B [38,5]

def code (m n : ℕ) : Prog 42 :=
  .prim (.copy 12 1) ⨾ scanL (bound n) m ⨾
    .ifBlank 18 (insertP (bound n)) (frmL 41 (bound n) [20,1])

theorem shape (m n : ℕ) : (code m n).LoopFree ∧ (code m n).CoinFree := by
  have hf (d : Fin 42) (ts : List (Fin 42)) := cf_frmL d (bound n) ts
  have hs := cf_scanL (bound n) m
  have hm := cf_mvL (5 : Fin 42) 1 (bound n)
  simp only [CoinFree] at *
  simp [code,insertP,LoopFree,coinFreeB,lf_scanL,lf_mvL,lf_frmL,hf,hs,hm]

noncomputable def machine (m n ℓ : ℕ) := parseCM [10,1] ℓ (code m n) (bound n) (bound n)

def update (T : Table) (x c : Word) : Word :=
  match T.lookup x with
  | none => encodeTuple [c,wire ((x,c)::T)]
  | some y => encodeTuple [y,wire T]

private theorem ins (n : ℕ) (s : Store 42) (T : Table) (x c : Word)
    (hx : x.length ≤ n) (hc : c.length ≤ n) (ht : (wire T).length ≤ n)
    (a : s 10=x) (b : s 38=c) (d : s 1=wire T)
    (h3 : s 3=[]) (h4 : s 4=[]) (h5 : s 5=[]) (h41 : s 41=[]) :
    run (insertP (bound n)) s 41 = encodeTuple [c,wire ((x,c)::T)] := by
  simp only [insertP,run_seq,run_prim]
  rw [run_frmL_full _ _ [10,3,2] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [Prim.apply,Function.update_apply,a,b,h3,bound] <;> omega)]
  rw [run_frmL_full _ _ [4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; subst i; simp [Prim.apply,Function.update_apply,a,b,h3,h4,bound,encodeTuple_cons,encodeTuple_nil,length_frame]; omega)]
  rw [run_mvL (i:=5) (j:=1) (by decide)]
  have le : (wire T).length ≤ bound n := by unfold bound; omega
  rw [run_frmL _ _ [38,5] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [clrL,Prim.apply,Function.update_apply,a,b,d,h3,h4,h5,List.take_of_length_le le,bound,encodeTuple_cons,encodeTuple_nil,length_frame] <;> omega)]
  simp only [clrL,Prim.apply,Function.update_apply] <;> simp [a,b,d,h3,h4,h5,h41,List.take_of_length_le le]
  simp [wire,tagged,GGM.encE,encodeTuple_cons,encodeTuple_nil]

private theorem execute (m n : ℕ) (T : Table) (x c : Word) (hm : T.length ≤ m)
    (hx : x.length ≤ n) (hc : c.length ≤ n) (ht : (wire T).length ≤ n)
    (he : ∀ e ∈ tagged T, EntOK (bound n) e) (hv : ∀ y, T.lookup x=some y → y.length ≤ n) :
    run (code m n) (Function.update (ld [10,1] [x,wire T]) 38 c) 41=update T x c := by
  let s := Prim.apply (.copy (12 : Fin 42) 1) (Function.update (ld [10,1] [x,wire T]) 38 c)
  change run (scanL (bound n) m ⨾ _) s 41 = _
  rw [run_seq,run_scanL _ _ (tagged T) s (by simpa [tagged] using hm) rfl rfl rfl rfl rfl rfl rfl he,run_ifBlank]
  have other (j : Fin 42) (hj : j≠12 ∧ j≠18 ∧ j≠19 ∧ j≠20 ∧ j≠21 ∧ j≠22 ∧ j≠23) :=
    scanEff_other (tagged T) s j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2.1 hj.2.2.2.2.2.2
  have vals := scanEff_lookup (tagged T) s (by rfl)
  rw [show s 10=x from rfl,lookup] at vals
  cases e : T.lookup x with
  | none =>
    simp only [e,Option.map_none,Prod.mk.injEq] at vals
    rw [if_pos vals.1,update,e]
    apply ins _ _ _ _ _ hx hc ht <;> rw [other _ (by decide)] <;> rfl
  | some y =>
    simp only [e,Option.map_some,Prod.mk.injEq] at vals
    rw [if_neg (by rw [vals.1]; decide),update,e]
    have hy := hv y e
    rw [run_frmL _ _ [20,1] _ (by decide) (by decide) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl
      · rw [vals.2.2]; unfold bound; omega
      · rw [other _ (by decide)]; change (wire T).length ≤ bound n; unfold bound; omega)]
    simp only [List.map_cons,List.map_nil,vals.2.2,other 1 (by decide),other 41 (by decide)]
    rfl

theorem law (m n ℓ : ℕ) (T : Table) (x : Word) (hm : T.length ≤ m) (hℓ : ℓ ≤ n)
    (hx : x.length ≤ n) (ht : (wire T).length ≤ n)
    (he : ∀ e ∈ tagged T, EntOK (bound n) e) (hv : ∀ y, T.lookup x=some y → y.length ≤ n) :
    (machine m n ℓ).run (encodeTuple [x,wire T]) = (uniformWord ℓ).map (update T x) := by
  rw [machine,run_parseCM _ (by unfold Reserved; decide) _ _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro w hw; simp at hw; rcases hw with rfl|rfl <;> unfold bound <;> omega)
    (by simp [encodeTuple_cons,encodeTuple_nil,length_frame,bound]; omega)]
  apply Probability.PMF.map_congr_on_support
  intro c hc
  have len : c.length=ℓ := by
    change c ∈ (uniformWord ℓ).support at hc
    rw [uniformWord,BitString.uniformList,PMF.support_map] at hc
    obtain ⟨r,_,rfl⟩ := hc
    simp
  exact execute m n T x c hm hx (len.le.trans hℓ) ht he hv

theorem cost (m n ℓ : ℕ) : (machine m n ℓ).cost ≤ KM*(400*(m+1)*(bound n+1)+3*ℓ)^2 := by
  apply (cost_parseCM_le _ _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [code,insertP,pcount,pcount_scanL,pcount_mvL,pcount_frmL]
  nlinarith

private theorem part (xs : List Word) (v : Word) (mem : v ∈ xs) :
    v.length ≤ (encodeTuple xs).length := by
  induction xs with
  | nil => cases mem
  | cons w ws ih =>
    rw [encodeTuple_cons,List.length_append,length_frame]
    rcases List.mem_cons.mp mem with rfl | ht
    · omega
    · have := ih ht; omega

/-- The persistent tape realizes the stable hash on every in-domain word, with
the output projected to the reply and the new encoded cache. -/
theorem hash_law (h : ROM.Params) (pub : Bool) (m n : ℕ) (s : ROM.State) (x : Word)
    (valid : x.length ≤ h.maxInput) (hm : s.table.length ≤ m)
    (hℓ : h.outLen ≤ n) (hx : x.length ≤ n) (ht : (wire s.table).length ≤ n) :
    (machine m n h.outLen).run (encodeTuple [x,wire s.table]) =
      (ROM.hash h pub x s).map (fun r => encodeTuple [r.1,wire r.2.table]) := by
  have he (e) (mem : e ∈ tagged s.table) : (GGM.encE e).length ≤ n :=
    (part _ _ (List.mem_map_of_mem mem)).trans ht
  have hv (y) (hit : s.table.lookup x=some y) : y.length ≤ n := by
    have member (T : Table) (h : T.lookup x=some y) : (x,y) ∈ T := by
      induction T with
      | nil => cases h
      | cons e T ih =>
        obtain ⟨u,v⟩ := e
        by_cases eq : x=u
        · subst u; simp [List.lookup] at h; subst v; simp
        · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,show (x==u)=false from beq_eq_false_iff_ne.mpr eq] using h))
    have mem := member _ hit
    have bound := he (x,false,y) (List.mem_map_of_mem (f:=fun e : Word × Word => (e.1,false,e.2)) mem)
    exact (part [x,[false],y] y (by simp)).trans bound
  rw [law m n _ _ _ hm hℓ hx ht (by intro e mem; have := he e mem; unfold EntOK bound; omega) hv]
  cases hit : s.table.lookup x with
  | none =>
    rw [hash_fresh _ _ _ _ valid hit,PMF.map_comp]
    congr 1
    funext c
    cases pub <;> simp [update,hit,Function.comp_def,program,record]
  | some y =>
    rw [hash_hit _ _ _ _ _ valid hit,PMF.pure_map]
    rw [show update s.table x=(fun _ => encodeTuple [y,wire s.table]) from funext fun c => by simp [update,hit]]
    cases pub <;> simp [record,PMF.map,Function.comp_def,PMF.bind_const]

/-- Install a verifier-supplied challenge at the chosen fresh point. The
challenge comes from the input packet, independently of the ROM sampler. -/
def givenCode (m n : ℕ) : Prog 42 := .prim (.copy 38 6) ⨾ .prim (.clear 6) ⨾ code m n
noncomputable def given (m n : ℕ) := parseM [10,1,6] (givenCode m n) (bound n) (bound n)

theorem given_shape (m n : ℕ) : (givenCode m n).LoopFree ∧ (givenCode m n).CoinFree := by
  have h := (shape m n).2
  simp only [CoinFree] at *
  simp [givenCode,LoopFree,coinFreeB,(shape m n).1,h]

theorem install_law (m n : ℕ) (T : Table) (x c : Word) (fresh : T.lookup x=none)
    (hm : T.length ≤ m) (hx : x.length ≤ n) (hc : c.length ≤ n) (ht : (wire T).length ≤ n) :
    (given m n).run (encodeTuple [x,wire T,c]) = PMF.pure (encodeTuple [c,wire ((x,c)::T)]) := by
  rw [given,run_parseM _ (by unfold Reserved; decide) _ (given_shape ..).1 (given_shape ..).2 _ _ _ rfl
    (by intro w hw; simp at hw; rcases hw with rfl|rfl|rfl <;> unfold bound <;> omega)
    (by simp [encodeTuple_cons,encodeTuple_nil,bound]; omega)]
  simp only [givenCode,run_seq,run_prim]
  -- The parser uses register 6 as a temporary. Blank it again before scanning.
  have he (e) (mem : e ∈ tagged T) : EntOK (bound n) e := by
    have hb : (GGM.encE e).length ≤ n := (part _ _ (List.mem_map_of_mem mem)).trans ht
    unfold EntOK bound; omega
  have hstart : (Prim.clear (6 : Fin 42)).apply ((Prim.copy 38 6).apply (ld [10,1,6] [x,wire T,c])) =
      Function.update (ld [10,1] [x,wire T]) 38 c := by
    funext j; simp [Prim.apply,ld,updApp,Function.update_apply]; split_ifs <;> simp_all
  rw [hstart,execute m n T x c hm hx hc ht he (by intro y hy; simp [fresh] at hy),update,fresh]

theorem given_cost (m n : ℕ) : (given m n).cost ≤ KM*(500*(m+1)*(bound n+1))^2 := by
  apply (cost_parseM_le _ (given_shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [givenCode,code,insertP,pcount,pcount_scanL,pcount_mvL,pcount_frmL]
  nlinarith

end Foundations.FSCacheTape
