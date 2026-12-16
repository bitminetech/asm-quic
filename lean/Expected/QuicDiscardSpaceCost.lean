import Expected.QuicDiscardSpaceRecords

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

/-- The wrapper, offset lookup, two bounded allocator calls and one timer
    call cost at most 5400 instructions in total. Retirement adds its
    independent ring-count term, including every record lookup. -/
def budget (pr : Profile) (m raw : Bytes) :=
  5400 + DropSpaceRecords.stepLimit pr (DropSpaceRecords.ring m (DropSpaceRecords.decode raw))

end Quic.DiscardSpace.Registered
