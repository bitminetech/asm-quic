import Reference.QuicAppPending

namespace Quic.Reference.AppPending.Vectors

private def active : Connection :=
  { state := 2, keys := 2, flags := 0, retire := noSlot, sent := 0, limit := 0 }

private def blank : Stream :=
  { id := 4, flags := 0, lost := 0, sent := 0, written := 0, limit := 0 }

private def fixture : List (Connection × List Stream × Bool × Bool) :=
  let hole := { blank with id := noSlot, flags := 0x200 }
  let first := { blank with id := 0 }
  let pair (last : Stream) := [hole, first, last]
  let streaming := { blank with flags := 0x10, sent := 7, written := 9, limit := 8 }
  let credit := { active with sent := 7, limit := 8 }
  [(active, [], false, false)] ++
  [0x40, 0x80, 0x100, 0x2000, 0x4000].map
    (fun flags => ({ active with flags }, [], true, true)) ++
  [({ active with flags := 0x4000, keys := 6 }, [], false, true),
   ({ active with flags := 0x4000, keys := 8 }, [], false, true),
   ({ active with flags := 0x4000, keys := 10, state := 1 }, [], false, true),
   ({ active with flags := 0x4000, keys := 10, state := 3 }, [], false, true),
   ({ active with keys := 10 }, [], false, false),
   ({ active with keys := 10, retire := 0 }, [], true, true),
   (active, [hole, { first with flags := 0x1100 }, blank], false, true),
   (active, pair blank, false, false),
   (active, pair { blank with flags := 0x1000 }, true, true),
   (active, pair { blank with flags := 0xc00 }, true, true),
   (active, pair { blank with flags := 0xa00 }, true, true),
   (active, pair { blank with flags := 0x880, lost := 1, written := 9 }, false, true),
   (active, pair { blank with flags := 0x80, lost := 1, written := 9 }, true, true),
   (active, pair { blank with flags := 0x80, lost := 256, written := 9 }, false, true),
   (active, pair { blank with flags := 0x80 }, true, true),
   (active, pair { blank with flags := 0x10 }, true, true),
   (active, pair { blank with flags := 0x30 }, false, false),
   ({ credit with limit := 7 }, pair streaming, false, true),
   (credit, pair streaming, true, true),
   (credit, pair { streaming with limit := 7 }, false, true),
   (credit, pair { streaming with limit := 6 }, false, true),
   (credit, pair { streaming with sent := 9, limit := 6 }, true, true)]

/-- The focused fixture checks both mode selectors for each input. The Boolean
expectations are shared with the C fixture, which additionally checks status
and preserves state, pointer words and adjacent output words. -/
theorem focused_fixture :
    fixture.length = 28 ∧
      fixture.all (fun (connection, streams, strict, heuristic) =>
        pending connection streams (1 <<< (63 : Nat)) == strict &&
          pending connection streams 0 == heuristic) = true := by
  decide +kernel

end Quic.Reference.AppPending.Vectors
