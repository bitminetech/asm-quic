import Proofs.QuicTPReadExtension

namespace Quic.TPRead.Registered
open Quic.HeapAlloc (Bytes)

theorem Extensions.failure {wire xs : Wire} (ext : Extensions wire xs) (bad : field xs = none)
    (c : Context) : parse c (wire.length / 2) {} wire = none := by
  rw [ext.parse_eq]
  by_cases empty : xs = []
  · subst xs;rfl
  · exact badField empty bad _ _ _

theorem Extensions.rollback {wire xs : Wire} {m t : Bytes}
    (ext : Extensions wire xs) (bad : field xs = none)
    (eq : ∀ i < extent, t i = m i) : outcome m t wire 8 := by
  rw [outcome,reference,after,ext.failure bad]
  exact ⟨rfl,eq⟩

theorem differentExtensions (c d : Context) :
    Extensions [17,1,0,17,0,15,2,1] [15,2,1] ∧
    field [15,2,1] = none ∧
    PublicWire c d [17,1,0,17,0,15,2,1] [17,1,255,17,0,15,63,2] := by
  refine ⟨.skip (id := 17) (v := [0]) (xs := [17,0,15,2,1]) rfl (by decide)
    (.skip (id := 17) (v := []) (xs := [15,2,1]) rfl (by decide) (.stop _)),rfl,?_⟩
  exact .next (id := 17) (v := [0]) (w := [255])
    (xs := [17,0,15,2,1]) (ys := [17,0,15,63,2]) rfl rfl rfl rfl rfl
    (.next (id := 17) (v := []) (w := []) (xs := [15,2,1]) (ys := [15,63,2])
      rfl rfl rfl rfl rfl (.stop rfl rfl rfl))

end Quic.TPRead.Registered
