import Definitions.Def_Foundations_DistinctECBGame

namespace Foundations.DistinctECB.Game
open SigabaNeo Cslib PRFOutputBlocks

theorem check_sound (n L : ℕ) (m : List Bool) (v : Σ t, Fin t ↪ BitString n)
    (h : check n L m = some v) : v.1 ≤ L ∧ (points v.2).flatten = m := by
  simp only [check,checkList] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  assumption

theorem check_complete (n L t : ℕ) (hn : 0 < n) (ht : t ≤ L) (e : Fin t ↪ BitString n) :
    check n L (points e).flatten = some ⟨t,e⟩ := by
  have hpts : points e = (List.ofFn e).map PRF.funWord := by simp [points,List.map_ofFn,Function.comp_def]
  have hx : blocks n (points e).flatten = List.ofFn e := by rw [hpts,blocks_flat _ hn]
  rw [check,hx,checkList,dif_pos (List.nodup_ofFn_ofInjective e.injective)]
  let e' : Fin (List.ofFn e).length ↪ BitString n :=
    ⟨(List.ofFn e).get,List.nodup_iff_injective_get.mp (List.nodup_ofFn_ofInjective e.injective)⟩
  have aux {a b : ℕ} (u : Fin a ↪ BitString n) (v : Fin b ↪ BitString n) (h : a = b)
      (hu : ∀ i, u i = v (i.cast h)) : (⟨a,u⟩ : Σ t, Fin t ↪ BitString n) = ⟨b,v⟩ := by
    subst b
    have he : u = v := Function.Embedding.ext hu
    rw [he]
  have he := aux e' e (List.length_ofFn ..) (by intro i; simp [e',List.get_eq_getElem]; rfl)
  have hp := congrArg (fun u : Σ t, Fin t ↪ BitString n => (points u.2).flatten) he
  change (if (List.ofFn e).length ≤ L ∧ (points e').flatten = _ then _ else _) = _
  rw [if_pos ⟨by simpa using ht,hp⟩,he]

theorem parse_bound (n L : ℕ) (q : List Bool) (z : Pair n) (hz : parse n L q = some z) : z.count ≤ L := by
  unfold parse at hz
  cases h : decodeArgs 2 q with
  | none => simp [h] at hz
  | some xs =>
    rcases xs with _|⟨x,_|⟨y,_|⟨a,rest⟩⟩⟩ <;> simp [h] at hz
    cases h₀ : check n L x with
    | none => simp [h₀] at hz
    | some v =>
      rcases v with ⟨t,e⟩
      have ht := (check_sound _ _ _ _ h₀).1
      cases h₁ : check n L y with
      | none => simp [h₀,h₁] at hz
      | some u =>
        rcases u with ⟨u,f⟩
        by_cases he : u = t
        · subst u
          simp [h₀,h₁] at hz
          subst z
          exact ht
        · simp [h₀,h₁,he] at hz

theorem parse_complete (n L t : ℕ) (hn : 0 < n) (ht : t ≤ L) (e f : Fin t ↪ BitString n) :
    parse n L (encodeTuple [(points e).flatten,(points f).flatten]) = some ⟨t,e,f⟩ := by
  rw [parse,show decodeArgs 2 (encodeTuple [(points e).flatten,(points f).flatten]) = _ from
    CPACipher.decodeArgs_encodeTuple [(points e).flatten,(points f).flatten]]
  simp [check_complete n L t hn ht]

end Foundations.DistinctECB.Game
