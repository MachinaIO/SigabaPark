import Definitions.Def_Foundations_DHROMDecisionAdversary

/-! # Native mixed-oracle simulation on reachable private stores
The Chapter 13 ROM reductions keep a serialized private cache and forward
interactive hardness or AE requests. Only reachable, correctly encoded
stores require a realization law. A fixed machine serves each local port. -/
namespace Foundations.ChapterThirteenPrivateStore
open SigabaNeo SigabaNeo.Inline Cslib ROM SigncryptionAEPorts
variable {n k : ℕ}

noncomputable def host {V U : Type} (route : Fin n → Option (Fin k))
    (F : Fin n → Word → V → PMF (Word × V)) (O : Fin k × Word → StateT U PMF Word)
    (q : Fin n × Word) (s : V × U) : PMF (Word × V × U) :=
  match route q.1 with
  | none => (F q.1 q.2 s.1).map fun r => (r.1,r.2,s.2)
  | some j => (O (j,q.2) s.2).map fun r => (r.1,s.1,r.2)

theorem run {V U : Type} (route : Fin n → Option (Fin k)) (M : Fin n → Machine)
    (F : Fin n → Word → V → PMF (Word × V)) (O : Fin k × Word → StateT U PMF Word)
    (enc : V → Word) (Good : V → Prop) (S L : ℕ) (A : Machine n) (input : Word) (v : V) (u : U)
    (init : Good v) (size : ∀ s,Good s → (enc s).length≤S)
    (outer : ∀ q t r,r∈(O q t).support → r.1.length≤L)
    (step : ∀ j q s,q.length≤A.time → Good s → route j=none →
      (M j).run (encodeTuple [enc s,q])=(F j q s).map (fun r => encodeTuple [r.1,enc r.2]))
    (keep : ∀ j (q : Word) s,q.length≤A.time → Good s → ∀ r∈(F j q s).support,Good r.2 ∧ r.1.length≤L) :
    (DHROMDecisionAdversary.machine route M S L A (enc v)).runWith O input u =
      (A.runWith (host route F O) input (v,u)).map (fun z => (z.1,z.2.2)) := by
  let H := ports route M (A.time+S+L+1) A.time L
  let J := host route F O
  have rep (j : Fin n) (q : Word) (s : V) (hq : q.length≤A.time) (hs : Good s) :
      Relay.FwdRuns O (H j) (Inline.layout q [] (enc s)) (fun t =>
        (J (j,q) (s,t)).map fun z => (Inline.layout q z.1 (enc z.2.1),z.2.2)) := by
    let D : Step n := fun op w _ => (F op w s).map (Prod.map id enc)
    have h := physicalAt route M D O A.time S L outer j q (enc s) hq (size s hs)
      (fun no => by simpa [D,PMF.map_comp,Function.comp_def] using step j q s hq hs no)
      (by
        intro r hr
        obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        obtain ⟨good,cap⟩ := keep j q s hq hs w hw
        exact ⟨cap,size _ good⟩)
    convert h using 1
    funext t
    cases eq : route j <;> simp [J,host,joint,eq,D,PMF.map_comp,Function.comp_def]
  have bounds (j : Fin n) (q : Word) (s : V) (t : U) (hq : q.length≤A.time) (hs : Good s)
      (r : Word × V × U) (hr : r∈(J (j,q) (s,t)).support) : Good r.2.1 ∧ r.1.length≤L := by
    dsimp only [J,host] at hr
    split at hr
    · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact keep j q s hq hs w hw
    · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact ⟨hs,outer _ _ w hw⟩
  exact InlineFwd.runWith_fwdMachine H A (enc v) _ L O enc Good J
    (fun j => Finset.single_le_sum (fun a _ => Nat.zero_le ((H a).time)) (Finset.mem_univ j))
    rep bounds v init rfl input u
end Foundations.ChapterThirteenPrivateStore
