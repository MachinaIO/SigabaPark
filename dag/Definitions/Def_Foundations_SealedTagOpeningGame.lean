import Definitions.Def_Foundations_SealedTagPosterior

/-! Theorem 9.3. The terminal verifier rejects replays and malformed words,
opens the payload with the pad at the submitted IV, splits off the final
tag bits and invokes the actual MAC verification experiment. -/
namespace Foundations.SealedTagOpeningGame
open Cslib SigabaNeo Probability.PMF SealedTagOneSignature SealedTagTrials
open SealedTagPosterior SealedTagTableTrials

def Well (v n : ℕ) (s : List Full) :=
  ∀ r∈s, r.iv.length=v ∧ r.pad.length=n ∧
    cache v n s (PRF.wordFun v r.iv)=some (PRF.wordFun n r.pad)

theorem maps {v n : ℕ} (s : List Full) (x : BitString v) (y : BitString n)
    (h : y∈(atIV s x).support) (a : BitString n) (ha : cache v n s x=some a) : y=a := by
  simpa [atIV,ha] using h

theorem add {v n : ℕ} (s : List Full) (x : BitString v) (y : BitString n)
    (m tag : W) (h : Well v n s) (hy : y∈(atIV s x).support) : Well v n (entry s m tag x y::s) := by
  intro r hr
  rw [update]
  rcases List.mem_cons.mp hr with rfl|hr
  · simp [entry,PRF.wordFun_funWord,PRF.funWord_length]
  · obtain ⟨hv,hp,he⟩ := h _ hr
    refine ⟨hv,hp,?_⟩
    by_cases eq : PRF.wordFun v r.iv=x
    · rw [eq] at he ⊢
      simp [maps s x y hy _ he]
    · simp [Function.update_of_ne eq,he]

theorem preserved (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n : ℕ) (q : Fin 1 × W)
    (s : List Full) (hs : Well v n s) (a : W) (s' : List Full)
    (H : (a,s')∈(lazyOracle p I k v n q s).support) : Well v n s' := by
  unfold lazyOracle at H
  split at H
  · rw [PMF.mem_support_bind_iff] at H
    obtain ⟨x,_,H⟩ := H
    rw [PMF.mem_support_bind_iff] at H
    obtain ⟨tag,_,H⟩ := H
    rw [PMF.mem_support_map_iff] at H
    obtain ⟨y,hy,e⟩ := H
    cases e
    exact add s x y _ tag hs hy
  · rw [PMF.mem_support_pure_iff] at H
    cases H
    exact hs

theorem absent (v n : ℕ) (s : List Full) (iv : W) (hv : iv.length=v) (hn : iv∉s.map Full.iv)
    (width : ∀ r∈s, r.iv.length=v) : cache v n s (PRF.wordFun v iv)=none := by
  induction s with
  | nil => rfl
  | cons r s ih =>
    have ne : PRF.wordFun v iv≠PRF.wordFun v r.iv := by
      intro eq
      have he := congrArg PRF.funWord eq
      have hr := width r (by simp)
      have re (w : W) (h : w.length=v) : PRF.funWord (PRF.wordFun v w)=w := h ▸ PRF.funWord_wordFun w
      rw [re iv hv,re r.iv hr] at he
      exact hn (by simp [he])
    rw [cache,Function.update_of_ne ne]
    exact ih (fun h => hn (by simp [h])) (fun a ha => width a (by simp [ha]))

noncomputable def openWith (p : MAC.Params) (I : Impl MAC.sig) (k : W) (t : ℕ) (u pad : W) :=
  let z := SealedTagExtraction.candidate t u pad
  MAC.forgeryWins p I k [] (encodeTuple [z.1,z.2])

noncomputable def chooseIV (v : ℕ) (z : W × List Full) : BitString v :=
  match decodeArgs 2 z.1 with
  | some [iv,_] => PRF.wordFun v iv
  | _ => fun _ => false

noncomputable def check (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ)
    (z : W × List Full) (y : BitString n) : PMF Bool :=
  match decodeArgs 2 z.1 with
  | some [iv,u] =>
    if z.1∈z.2.map packet ∨ iv.length≠v ∨ u.length<t ∨ n<u.length then PMF.pure false
    else openWith p I k t u (PRF.funWord y)
  | _ => PMF.pure false

theorem selected_open (p : MAC.Params) (I : Impl MAC.sig) (k : W) (n t : ℕ)
    (w iv u : W) (s : List Full) (r : Full) (dec : decodeArgs 2 w=some [iv,u])
    (hr : s.reverse.find? (fun a => a.iv==iv)=some r) :
    repeated p I k n t w s = if w∈s.map packet ∨ u.length<t ∨ n<u.length then PMF.pure false
      else openWith p I k t u r.pad := by
  simp only [repeated,hit,dec,hr,Option.elim_some,selected,SealedTagRepeated.verify,List.map_map]
  rw [← List.map_reverse,List.find?_map]
  change (if w∈s.map (wire ∘ keep r.index) ∨ u.length<t ∨ n<u.length then _ else
    match (s.reverse.find? (fun a => a.iv==iv)).map (keep r.index) with
    | some r => _
    | none => _) = _
  have eq : wire ∘ keep r.index=packet := rfl
  rw [eq,hr]
  split
  · rfl
  · simp [keep,record,openWith,MAC.forgeryWins,EtM.decodeArgs_pair]

theorem terminal_law (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ)
    (w : W) (s : List Full) (good : Well v n s) :
    (atIV s (chooseIV v (w,s))).bind (check p I k v n t (w,s)) =
      terminal p I k v n t (w,s) := by
  unfold chooseIV check
  split
  next iv u dec =>
    cases e : s.reverse.find? (fun r => r.iv==iv) with
    | some r =>
      have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some e)
      have hi : r.iv=iv := by simpa using List.find?_some e
      obtain ⟨hv,hp,hc⟩ := good r mem
      rw [hi] at hv hc
      simp only [terminal,hit,dec,e,Option.isSome_some,ite_true,selected_open p I k n t w iv u s r dec e,
        atIV,hc,Option.elim_some,PMF.pure_bind,hv,ne_eq,eq_self,not_true_eq_false,or_false,false_or]
      have he : PRF.funWord (PRF.wordFun n r.pad)=r.pad := hp ▸ PRF.funWord_wordFun r.pad
      rw [he]
    | none =>
      have absentIV : iv∉s.map Full.iv := by
        intro hm
        obtain ⟨r,hr,er⟩ := List.mem_map.mp hm
        have hr' := (List.find?_eq_none.mp e) r (List.mem_reverse.mpr hr)
        simp [er] at hr'
      have freshWord : w∉s.map packet := by
        intro hw
        obtain ⟨r,hr,eq⟩ := List.mem_map.mp hw
        have hi := congrArg (decodeArgs 2) eq
        simp only [packet,EtM.decodeArgs_pair,dec,Option.some.injEq,List.cons.injEq] at hi
        exact absentIV (List.mem_map.mpr ⟨r,hr,hi.1⟩)
      simp only [terminal,hit,dec,e,Option.isSome_none,Bool.false_eq_true,ite_false,SealedTagIdealAssembly.fresh,
        SealedTagIdealAssembly.payload,freshWord,absentIV,not_false_eq_true,true_and,false_or]
      by_cases ok : iv.length=v ∧ t≤u.length ∧ u.length≤n
      · obtain ⟨hv,ht,hn⟩ := ok
        have he := absent v n s iv hv absentIV (fun r hr => (good r hr).1)
        simp only [hv,ne_eq,eq_self,not_true_eq_false,not_lt.mpr ht,not_lt.mpr hn,false_or,ite_false,le_refl,ht,hn,true_and,ite_true,
          atIV,he,Option.elim_none,Option.elim_some,SealedTagPosterior.dist,SealedTagFreshSecurity.fresh,uniformWord,BitString.uniformList,PMF.bind_map]
        apply congrArg (PMF.bind _)
        funext y
        simp [openWith,SealedTagExtraction.candidate,SealedTagExtraction.plain,SealedTagFreshSecurity.splitCandidate,Function.comp_def,PRF.funWord]
      · have bad : iv.length≠v ∨ u.length<t ∨ n<u.length := by omega
        simp [bad,ok]
  next nd =>
    have hh : hit w s=none := by unfold hit;split <;> simp_all
    have hp : SealedTagIdealAssembly.payload v n t w (s.map Full.iv)=none := by
      unfold SealedTagIdealAssembly.payload;split <;> simp_all
    simp [terminal,hh,SealedTagIdealAssembly.fresh,hp,check]

end Foundations.SealedTagOpeningGame
