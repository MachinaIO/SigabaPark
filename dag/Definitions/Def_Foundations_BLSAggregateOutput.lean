import Definitions.Def_Foundations_BLSAggregateAccepted
import Definitions.Def_Foundations_BLSReferenceBound

/-! # Recovering verified aggregate rows from the forger's actual output -/
namespace Foundations.BLSAggregateOutput
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSAggregateROM BLSAggregateAccepted
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)

noncomputable def unpackKey (pop : Bool) (w : Word) : Option (Key P × Word) := do
  if pop then
    let [u,proof] ← decodeArgs 2 w | none
    let k ← readKey P u
    return (k,proof)
  else
    let k ← readKey P w
    return (k,[])

theorem retained (pop : Bool) (J : PopHash P) (w : Word) (k : Key P)
    (h : parseKey P pop J w = some k) :
    ∃ proof, unpackKey P pop w = some (k,proof) ∧
      (pop = true → BLSArithmetic.Accepts P (exponentOf P k) (J k) proof) := by
  classical
  cases pop
  · change readKey P w = some k at h
    exact ⟨[],by simp [unpackKey,h],by simp⟩
  · unfold parseKey at h
    simp only [ite_true] at h
    cases ha : decodeArgs 2 w with
    | none => simp [ha] at h
    | some args =>
      rcases args with _|⟨u,_|⟨p,_|⟨t,ts⟩⟩⟩ <;> simp [ha] at h
      cases hk : readKey P u with
      | none => simp [hk] at h
      | some k' =>
        simp only [hk,Option.bind_some] at h
        split at h
        next hv =>
          cases h
          exact ⟨p,by simp [unpackKey,ha,hk],fun _ => hv⟩
        next => contradiction

noncomputable def rows (pop : Bool) (ks : List Word) (ms : List I) :
    Option (List (Submitted P I)) := do
  let ps ← ks.mapM (unpackKey P pop)
  return (ps.zip ms).map (fun ((k,proof),m) => ((k,m),proof))

theorem validated (pop : Bool) (J : PopHash P) (ks : List Word) (ms : List I)
    (chosen : List (Key P)) (hs : ks.mapM (parseKey P pop J) = some chosen) (hl : ks.length=ms.length) :
    ∃ ss, rows P pop ks ms = some ss ∧ ss.map Prod.fst = chosen.zip ms ∧
      ss.length=ks.length ∧ (∀ s∈ss, pop=true →
        BLSArithmetic.Accepts P (exponentOf P s.1.1) (J s.1.1) s.2) ∧
      ∀ kv m, (kv,m) ∈ ks.zip ms → ∀ k proof, unpackKey P pop kv = some (k,proof) →
        ((k,m),proof)∈ss := by
  induction ks generalizing chosen ms with
  | nil =>
    simp at hs hl
    subst chosen
    have em := List.length_eq_zero_iff.mp hl.symm
    subst ms
    exact ⟨[],rfl,rfl,rfl,by simp,by simp⟩
  | cons w ws ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      cases hk : parseKey P pop J w with
      | none => simp [List.mapM_cons,hk] at hs
      | some k =>
        cases ht : ws.mapM (parseKey P pop J) with
        | none => simp [List.mapM_cons,hk,ht] at hs
        | some ks =>
          simp [List.mapM_cons,hk,ht] at hs
          subst chosen
          obtain ⟨p,hw,hp⟩ := retained P pop J w k hk
          obtain ⟨ss,hr,hmap,hlen,hgood,hmem⟩ := ih ms ks ht (by simpa using hl)
          have hr' : rows P pop (w::ws) (m::ms) = some (((k,m),p)::ss) := by
            unfold rows at hr ⊢
            cases hs : ws.mapM (unpackKey P pop) <;> simp [hs] at hr
            simp [List.mapM_cons,hw,hs,←hr]
          refine ⟨_,hr',by simp [hmap],by simp [hlen],?_,?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl|h
            · exact hp
            · exact hgood s h
          · intro v j hv k' p' he
            rcases List.mem_cons.mp hv with h|h
            · cases h
              rw [hw] at he
              cases he
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hmem v j h k' p' he)

noncomputable def extract (pop : Bool) (T : BLSArithmetic.Transfer P) (N : ℕ)
    (honest : Word) (marks : I → Bool) (H : Hash (I:=I) P) (J : PopHash P) (w : Word) : PMF Word :=
  (do
    let [ks,ms,sig] ← decodeArgs 3 w | none
    let kv ← AggregateSignature.decodeVec ks
    let mv ← AggregateSignature.decodeVec ms
    if kv.length ≠ mv.length ∨ N < kv.length then none else
      let msgs ← mv.mapM (decodeBy code)
      let ss ← rows P pop kv msgs
      return BLSAggregateWire.extractWire P T pop (ss.map (wire P pop honest marks H J)) sig).getD (PMF.pure [])

theorem map_length {X Y : Type} (f : X → Option Y) (xs : List X) (ys : List Y)
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at h; simp [←h]
  | cons x xs ih =>
    cases hx : f x <;> cases ht : xs.mapM f <;> simp [List.mapM_cons,hx,ht] at h
    subst ys; simp [ih _ ht]

theorem found (pop : Bool) (T : BLSArithmetic.Transfer P) (N : ℕ) (hn : N<P.val.q)
    (a b : Scalar P) (marks : I → Bool) (H : Hash (I:=I) P) (J : PopHash P) (w : Word)
    (signed : List I) (m : I) (S : Finset I)
    (success : BLSAggregateROM.finish P code pop N (table P pop a b marks H) (popTable P a b J)
      (publicKey P pop (popTable P a b J) a) w signed = some (m,S)) (hm : marks m=true) :
    S = signed.toFinset ∧ extract P code pop T N (key P a).val marks H J w =
      PMF.pure (P.val.g1 (a.val*b.val%P.val.q)) := by
  classical
  let pk := publicKey P pop (popTable P a b J) a
  let H' := table P pop a b marks H
  let J' := popTable P a b J
  change BLSAggregateROM.finish P code pop N H' J' pk w signed = _ at success
  unfold BLSAggregateROM.finish at success
  unfold extract
  cases ha : decodeArgs 3 w with
  | none => simp [ha] at success
  | some args =>
    rcases args with _|⟨ks,_|⟨ms,_|⟨sig,_|⟨u,us⟩⟩⟩⟩ <;> simp [ha] at success
    cases hk : AggregateSignature.decodeVec ks <;> simp [hk] at success
    rename_i kv
    cases hmsg : AggregateSignature.decodeVec ms <;> simp [hmsg] at success
    rename_i mv
    obtain ⟨goodSize,success⟩ := success
    have good : ¬(kv.length ≠ mv.length ∨ N < kv.length) := by omega
    cases hks : kv.mapM (parseKey P pop J') <;> simp only [hks,Option.bind_some,Option.bind_none,reduceCtorEq] at success
    rename_i chosen
    cases hms : mv.mapM (decodeBy code) <;> simp only [hms,Option.bind_some,Option.bind_none,reduceCtorEq] at success
    rename_i msgs
    split at success
    next hv =>
      cases hf : (kv.zip msgs).find? (fun x => decide (x.1=pk) && !decide (x.2 ∈ signed)) with
      | none => simp [hf] at success
      | some x =>
        rcases x with ⟨keyWord,j⟩
        have found := List.find?_some hf
        simp at found
        have hresult : (j,signed.toFinset)=(m,S) := by simpa [hf] using success
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hresult
        have hsize := map_length (decodeBy code) mv msgs hms
        obtain ⟨ss,hrows,hmap,hlen,hp,hentry⟩ := validated P pop J' kv msgs chosen hks (by omega)
        have keyOk := BLSKeyEncoding.parse_public_key P pop J' a
        obtain ⟨proof,validKey,_⟩ := retained P pop J' pk (key P a) keyOk
        have mem := hentry keyWord j (List.mem_of_find?_eq_some hf) (key P a) proof (by rw [found.1]; exact validKey)
        refine ⟨rfl,?_⟩
        simp [ha,hk,hmsg,good,hms,hrows]
        apply extract_accepted P pop T a b marks H J ss sig (by rw [hmap]; exact hv) hp
        · exact ⟨_,mem,rfl,hm⟩
        · omega
    next => contradiction

end Foundations.BLSAggregateOutput
