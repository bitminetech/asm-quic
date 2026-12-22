import Proofs.QuicExpandLabelRISCV64Sites

namespace Quic.ExpandLabel.RISCV64.ABI
open Crypto.RISCV64 Crypto.Reference
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Quic.HkdfExtract.RISCV64.ABI

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
variable {base : Addr} {s t u : CPU} {xs : List (List Access)} {r : Reg}
variable {b : ExpandBuffers} {prk msg : ByteList} {n j : Nat}

theorem preSafe (hr : r = 3#5 ∨ r = 4#5) : Good base r (preflightEvents base b s msg n) := by
  let start := routineAddress base expand
  have first : Good base r (prologueEvents .hkdfExpand start (s.reg 2#5) ++
      lengthEvents (start + 0x1c#64) b.length) := by
    simp only [start,prologueEvents,frameSlots,spillEvents,lengthEvents,fetchEvents,List.map_cons,
      List.map_nil,routineAddress,BitVec.add_assoc,Good,List.all_append,List.all_cons,List.all_nil,check,cancel]
    rcases hr with rfl|rfl <;> decide +kernel
  have rest : Good base r (scratchEvents (start + 0x32#64) b.info.base b.scratch.base) ∧
      Good base r (fetchEvents (start + 0x44#64) [(0,4),(4,4)]) ∧
      Good base r (outputEvents (start + 0x4c#64) b.output.base) ∧
      Good base r (fetchEvents (start + 0x56#64) [(0,4),(4,4)]) := by
    simp only [start,scratchEvents,outputEvents,fetchEvents,List.map_cons,List.map_nil,
      routineAddress,BitVec.add_assoc,Good,List.all_append,List.all_cons,List.all_nil,check,cancel]
    rcases hr with rfl|rfl <;> decide +kernel
  unfold preflightEvents
  split
  · exact first
  · split
    · exact append.mpr ⟨first,rest.1⟩
    · split
      · exact append.mpr ⟨append.mpr ⟨first,rest.1⟩,rest.2.1⟩
      · split
        · exact append.mpr ⟨append.mpr ⟨append.mpr ⟨first,rest.1⟩,rest.2.1⟩,rest.2.2.1⟩
        · exact append.mpr ⟨append.mpr ⟨append.mpr ⟨append.mpr ⟨first,rest.1⟩,rest.2.1⟩,rest.2.2.1⟩,
            rest.2.2.2⟩

theorem backSafe (hr : r = 3#5 ∨ r = 4#5) : Good base r
    (epilogueEvents .hkdfExpand (routineAddress base expand + 0x1cc#64) (localStack s)) := by
  simp only [epilogueEvents,frameSlots,spillEvents,List.map_cons,List.map_nil,
    routineAddress,BitVec.add_assoc,Good,List.all_append,List.all_cons,List.all_nil,check,cancel]
  rcases hr with rfl|rfl <;> decide +kernel

end Quic.ExpandLabel.RISCV64.ABI
