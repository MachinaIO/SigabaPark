import Definitions.Def_Foundations_FSNativeSession

/-! # Uniform memory and tape budgets at the guessed soundness query
A live prefix at index j can have inserted at most j entries. Each insertion
adds precisely one framed address and challenge to the cache encoding. Both
the programmed challenge tape and the random-oracle tape can therefore use
fixed bounds determined before seeing any adversarial data. -/
namespace Foundations.FSPrefixSpace
open SigabaNeo Cslib ROM FSHistorySound FSSavedRun FiatShamirROMSound
open SigabaNeo.Tape.Prog Turing

def perEntry (h : ROM.Params) := 4*(h.maxInput+h.outLen)+11

theorem grow (h : ROM.Params) (q : Port) (s : ROM.State) (r : Word × ROM.State)
    (mem : r ∈ (O h q s).support) : r.2.table.length≤s.table.length+1 ∧
    (FSCacheTape.wire r.2.table).length ≤ (FSCacheTape.wire s.table).length+perEntry h := by
  by_cases valid : q.2.length≤h.maxInput
  · cases hit : s.table.lookup q.2 with
    | none =>
      rw [O,hash_fresh _ _ _ _ valid hit] at mem
      obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
      have len := BitString.length_of_mem_support_uniformList hc
      simp [program,record,FSCacheTape.wire,FSCacheTape.tagged,GGM.encE,encodeTuple_cons,encodeTuple_nil,perEntry]
      omega
    | some a =>
      rw [O,hash_hit _ _ _ _ _ valid hit,PMF.mem_support_pure_iff] at mem
      subst r;simp [record]
  · simp [O,ROM.hash,valid] at mem;subst r;simp [record]

theorem storeBound {α} (h : ROM.Params) (P : Split.Prog Port Word α) (s : ROM.State) (j : ℕ)
    (q : Port) (st : ROM.State) (k : Word → Split.Prog Port Word α)
    (mem : Sum.inr (q,st,k) ∈ (pause (O h) P s j).support) :
    st.table.length≤s.table.length+j ∧
    (FSCacheTape.wire st.table).length≤(FSCacheTape.wire s.table).length+j*perEntry h := by
  induction P using PFunctor.FreeM.recOn generalizing s j with
  | pure a => simp [pause] at mem
  | liftBind op next ih =>
    cases op with
    | inl b =>
      obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff ..).mp mem
      exact ih a s j ha
    | inr port =>
      cases j with
      | zero => simp [pause] at mem;rcases mem with ⟨rfl,rfl,rfl⟩;simp
      | succ j =>
        obtain ⟨r,hr,rest⟩ := (PMF.mem_support_bind_iff ..).mp mem
        obtain ⟨h1,h2⟩ := grow h port s r hr
        obtain ⟨a,b⟩ := ih r.1 r.2 j rest
        rw [Nat.succ_mul];omega

def room (h : ROM.Params) (j : ℕ) := h.maxInput+h.outLen+j*perEntry h

/-- A uniform tape uses j slots and a public clock at the guessed position.
Its output includes the externally supplied challenge and the actual updated cache. -/
theorem install {α} (h : ROM.Params) (P : Split.Prog Port Word α) (j : ℕ) (q : Port)
    (st : ROM.State) (k : Word → Split.Prog Port Word α)
    (mem : Sum.inr (q,st,k) ∈ (pause (O h) P empty j).support) (ok : fresh h q st=true)
    (c : Word) (hc : c.length=h.outLen) :
    (FSCacheTape.given j (room h j)).run (encodeTuple [q.2,FSCacheTape.wire st.table,c]) =
    PMF.pure (encodeTuple [c,FSCacheTape.wire ((q.2,c)::st.table)]) := by
  obtain ⟨size,bytes⟩ := storeBound h P empty j q st k mem
  simp only [empty,List.length_nil,Nat.zero_add] at size
  change (FSCacheTape.wire st.table).length≤0+j*perEntry h at bytes
  simp only [fresh,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at ok
  apply FSCacheTape.install_law _ _ _ _ _ ok.2 size <;> dsimp [room] <;> omega
end Foundations.FSPrefixSpace
