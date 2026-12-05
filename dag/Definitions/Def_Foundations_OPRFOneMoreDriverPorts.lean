import Definitions.Def_Foundations_OPRFOneMoreDriverLayout
/-! # Persistent local ports of the one-more reducer
The two source hash channels use one serialized state. The readout
returns the journal, including on a run with no digest queries. -/
namespace Foundations.OPRFOneMoreDriverPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM
open Cascade.PacketChain OPRFOneMoreDriverLayout
open OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreCacheTapes OPRFOneMoreFirstCache OPRFOneMoreBankExecution OPRFOneMoreOutputTape FSCacheTape
variable {G : Type} [DecidableEq G]

def store (C : Codec G ROM.Word) (T : ROM.Table) (s : Cache ROM.Word G ROM.Word) (xs : List G) :=
  encodeTuple [wire T,unary s.first.length,words C xs,wire (secondTable C.group s),output C s]

theorem journal (C : Codec G ROM.Word) (B : ℕ) (T : ROM.Table) (s : Cache ROM.Word G ROM.Word) (xs : List G)
    (h : (store C T s xs).length ≤ B) :
    (readJournal B).M.run (store C T s xs)=PMF.pure (encodeTuple [output C s,store C T s xs]) := readJournal_run _ _ _ _ _ _ h

noncomputable def firstEnd (B : ℕ) := chain (unpackC B) (fun b => chain (unpackD b) finishFirst)
noncomputable def secondEnd (B : ℕ) := chain (unpackA B) (fun b => chain (unpackB b) finishSecond)

theorem firstEnd_run (B : ℕ) (idx v t i bank u j : ROM.Word) (h : (encodeTuple [encodeTuple [encodeTuple [idx,v],t,i,bank],u,j]).length ≤ B) :
    (firstEnd B).M.run (encodeTuple [encodeTuple [encodeTuple [idx,v],t,i,bank],u,j])=PMF.pure (encodeTuple [v,encodeTuple [t,i,bank,u,j]]) := by
  apply pure_chain _ _ _ _ (unpackC_run _ _ _ _ h)
  intro h1
  have e : encodeTuple [encodeTuple [idx,v],t,i,bank] ++ encodeTuple [u,j] = encodeTuple [encodeTuple [idx,v],t,i,bank,u,j] := by simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e] at h1 ⊢
  apply pure_chain _ _ _ _ (unpackD_run _ _ _ _ _ _ _ h1)
  intro h2
  have e : encodeTuple [idx,v] ++ encodeTuple [t,i,bank,u,j] = encodeTuple [idx,v,t,i,bank,u,j] := by simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e] at h2 ⊢
  exact finishFirst_run _ _ _ _ _ _ _ _ h2

theorem secondEnd_run (B : ℕ) (v u j t i bank : ROM.Word) (h : (encodeTuple [encodeTuple [encodeTuple [v,u],j],t,i,bank]).length ≤ B) :
    (secondEnd B).M.run (encodeTuple [encodeTuple [encodeTuple [v,u],j],t,i,bank])=PMF.pure (encodeTuple [v,encodeTuple [t,i,bank,u,j]]) := by
  apply pure_chain _ _ _ _ (unpackA_run _ _ _ _ _ h)
  intro h1
  have e : encodeTuple [encodeTuple [v,u],j] ++ encodeTuple [t,i,bank] = encodeTuple [encodeTuple [v,u],j,t,i,bank] := by simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e] at h1 ⊢
  apply pure_chain _ _ _ _ (unpackB_run _ _ _ _ _ _ h1)
  intro h2
  have e : encodeTuple [v,u] ++ encodeTuple [j,t,i,bank] = encodeTuple [v,u,j,t,i,bank] := by simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e] at h2 ⊢
  exact finishSecond_run _ _ _ _ _ _ _ h2

noncomputable def firstM (B m n w : ℕ) := chain (firstInput B) (fun b =>
  carry (firstArgs b) (fun c => OPRFOneMoreBankCache.stage c m n w) firstEnd)
noncomputable def secondM (B m n w ell : ℕ) := chain (secondInput B) (fun b =>
  chain (secondArgs b) (fun c => chain (OPRFOneMoreHashTransaction.stage c m n w ell) secondEnd))

theorem firstLaw (C : Codec G ROM.Word) (B m n w : ℕ) (width : ∀ v,(C.group v).length=w)
    (T : ROM.Table) (s : Cache ROM.Word G ROM.Word) (rep : Represents C.group T s) (cover : Covered s)
    (x : ROM.Word) (g : G) (xs : List G) (hm : T.length ≤ m) (hx : x.length ≤ n) (ht : (wire T).length ≤ n)
    (hi : (encodeTuple [x,store C T s (g::xs)]).length ≤ B) :
    let r := OPRFOneMoreHashTransaction.next C s T x g xs
    (firstM B m n w).M.run (encodeTuple [x,store C T s (g::xs)])=PMF.pure (encodeTuple [C.group r.group,store C r.table r.cache r.bank]) := by
  intro r
  apply pure_chain _ _ _ _ (firstInput_run _ _ _ hi)
  intro fit
  let a := unary s.first.length
  let bank := words C (g::xs)
  let u := wire (secondTable C.group s)
  let j := output C s
  have h := firstArgs_run _ x (wire T) a bank u j fit
  apply pure_carry _ _ _ _ _ _ _ h
  · intro cap
    exact OPRFOneMoreHashTransaction.first C _ m n w width T s rep x g xs hm hx ht
      ((Cascade.PacketRoute.field_len _ _ (List.Mem.head _)).trans cap)
  intro cap
  obtain ⟨stable,journalEq⟩ := OPRFOneMoreHashTransaction.stable C s T x g xs cover
  change r.cache.second=s.second at stable
  change output C r.cache=output C s at journalEq
  have eq : secondTable C.group r.cache=secondTable C.group s := by simp [secondTable,stable]
  unfold store
  rw [eq,journalEq]
  exact firstEnd_run _ (unary ((inputs r.cache).idxOf x)) (C.group r.group) _ _ _ u j cap

theorem secondLaw (C : Codec G ROM.Word) (B m n w ell : ℕ) (width : ∀ v,(C.group v).length=w)
    (T : ROM.Table) (s : Cache ROM.Word G ROM.Word) (rep : Represents C.group T s) (cover : Covered s)
    (x : ROM.Word) (g v : G) (xs : List G) (hm : T.length ≤ m) (hx : x.length ≤ n) (ht : (wire T).length ≤ n)
    (hd : s.second.length ≤ m) (hl : ell ≤ n) (hk : (secondKey C.group x v).length ≤ n) (ht2 : (wire (secondTable C.group s)).length ≤ n)
    (hi : (encodeTuple [x,C.group v,store C T s (g::xs)]).length ≤ B) :
    let r := OPRFOneMoreHashTransaction.next C s T x g xs
    (secondM B m n w ell).M.run (encodeTuple [x,C.group v,store C T s (g::xs)]) =
      (OPRFOneMoreClient.secondLaw (uniformWord ell) r.cache x v).map (fun z => encodeTuple [z.1,store C r.table z.2 r.bank]) := by
  intro r
  apply pure_chain _ _ _ _ (secondInput_run _ _ _ _ hi)
  intro fit
  apply pure_chain _ _ _ _ (secondArgs_run _ _ _ _ _ _ _ _ fit)
  intro cap
  have law := OPRFOneMoreHashTransaction.native C _ m n w ell width T s rep cover x g v xs hm hx ht hd hl hk ht2 cap
  rw [← PMF.bind_pure_comp]
  apply map_chain _ _ _ _ _ law
  intro z hz bound
  have e : z.2.first=r.cache.first := by
    unfold OPRFOneMoreClient.secondLaw at hz
    split at hz
    · have h := (PMF.mem_support_pure_iff ..).mp hz;rw [h]
    · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;rfl
  simp only [Function.comp_apply,store,e]
  exact secondEnd_run _ _ _ _ _ _ _ bound

end Foundations.OPRFOneMoreDriverPorts
