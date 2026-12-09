import Definitions.Def_Foundations_OkamotoPrivateFetch
import Definitions.Def_Foundations_OkamotoSixPortCost
import Definitions.Def_Foundations_QFetchU

/-! A single five-channel source receives its public input through a hidden
fetch. The private state remains available to the five local handlers and
the protected caller. Neither the initial nor the terminal store is supplied
to the source as an oracle reply by the fetch. -/
namespace Foundations.OkamotoPrivateHost
open SigabaNeo Cslib ShamirRoot
abbrev Word := List Bool
structure Config where
  A : Machine 5
  ports : Fin 5 → Machine
  U : ℕ
  S : ℕ
  L : ℕ
noncomputable def fetcher (i : Config) := QFetchU.machine [] i.U i.A
noncomputable def budget (i : Config) := 2*((fetcher i).time+i.S)+2
noncomputable def config (i : Config) : BLSInline.Config :=
  ⟨6,Fin.lastCases (OkamotoPrivateFetch.machine (budget i)) i.ports,i.S,i.L+i.U⟩
noncomputable def machine (i : Config) := BLSInline.machine (config i) (fetcher i)
def enc {S : Type} (publicKey privateState : S → Word) (s : S) := encodeTuple [publicKey s,privateState s]
noncomputable def joint {S : Type} (O : Fin 5 × Word → StateT S PMF Word) (key : S → Word)
    (q : Fin 6 × Word) (s : S) : PMF (Word × S) := Fin.lastCases (PMF.pure (key s,s)) (fun j => O (j,q.2) s) q.1
theorem run {S : Type} (i : Config) (O : Fin 5 × Word → StateT S PMF Word) (key priv : S → Word) (Good : S → Prop)
    (cap : ∀ s,Good s → (enc key priv s).length ≤ i.S) (readable : ∀ s,Good s → (key s).length ≤ i.U)
    (localCall : ∀ j q s,q.length≤(fetcher i).time → Good s →
      (i.ports j).run (encodeTuple [q,enc key priv s])=(O (j,q) s).map (fun z => encodeTuple [z.1,enc key priv z.2]))
    (inv : ∀ j q s,q.length≤(fetcher i).time → Good s → ∀ z∈(O (j,q) s).support,Good z.2 ∧ z.1.length ≤ i.L)
    (s : S) (hs : Good s) :
    (machine i).run (enc key priv s)=
      (i.A.runWith O (key s) s).map (fun z => Inline.pairOut z.1 (enc key priv z.2)) := by
  let J := joint O key
  have step (j : Fin 6) (q : Word) (v : S) (hq : q.length≤(fetcher i).time) (hv : Good v) :
      ((config i).localM j).run (encodeTuple [q,enc key priv v])=(J (j,q) v).map (fun z => encodeTuple [z.1,enc key priv z.2]) := by
    induction j using Fin.lastCases with
    | last =>
      have h := cap v hv
      have fit : (encodeTuple [q,enc key priv v]).length≤budget i := by
        simp only [budget,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,List.length_append,Turing.MultiTapeTM.length_frame,List.length_nil];omega
      simpa only [enc,config,Fin.lastCases_last,J,joint,PMF.pure_map,Function.comp_apply] using OkamotoPrivateFetch.run (budget i) q (key v) (priv v) fit
    | cast j => simpa [config,J,joint] using localCall j q v hq hv
  have stable (j : Fin 6) (q : Word) (v : S) (hq : q.length≤(fetcher i).time) (hv : Good v) :
      ∀ z∈(J (j,q) v).support,Good z.2 ∧ z.1.length≤(config i).replyLen := by
    induction j using Fin.lastCases with
    | last =>
      intro z hz
      obtain rfl := (PMF.mem_support_pure_iff ..).mp (show z∈(PMF.pure (key v,v)).support by simpa only [J,joint,Fin.lastCases_last] using hz)
      exact ⟨hv,(readable v hv).trans (Nat.le_add_left ..)⟩
    | cast j =>
      intro z hz
      obtain ⟨ok,len⟩ := inv j q v hq hv z (by simpa only [J,joint,Fin.lastCases_castSucc] using hz)
      exact ⟨ok,len.trans (Nat.le_add_right ..)⟩
  have pass := BLSInline.run (config i) (fetcher i) J (enc key priv) Good cap step stable s hs
  have fetch := QFetchU.machine_law (x:=[]) [] i.U J i.A s (by
    intro z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp (show z∈(PMF.pure (key s,s)).support by simpa only [J,joint,Fin.lastCases_last] using hz)
    exact readable s hs)
  simp only [J,joint,Fin.lastCases_last,Fin.lastCases_castSucc,PMF.pure_bind] at fetch
  have same : (fun q : Fin 5 × Word => J (q.1.castSucc,q.2))=O := by
    funext q v;cases q; simp only [J,joint,Fin.lastCases_castSucc]
  change (QFetchU.machine [] i.U i.A).runWith J [] s=i.A.runWith (fun q : Fin 5 × Word => J (q.1.castSucc,q.2)) (key s) s at fetch
  rw [same] at fetch
  exact pass.trans (congrArg (PMF.map _) fetch)
end Foundations.OkamotoPrivateHost
