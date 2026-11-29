import Definitions.Def_SerpentineRawRoles
open SigabaNeo SerpentinePrimary
theorem solution {α : Type} (view : Bool → Bool → α) (f t m : Bool) :
    view f ((t ^^ true) ^^ (!m)) = view f (t ^^ m) := by cases t <;> cases m <;> rfl
