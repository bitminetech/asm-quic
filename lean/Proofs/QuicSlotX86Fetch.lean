import Expected.QuicSlotX86Fetch
import Proofs.QuicRd8X86_64

namespace Quic.Slot.X86_64

open X86

theorem retire {base : Word} {s t u : Cpu} {events : List Observation} {i : Instr}
    (n : Nat) (bounded : n < 45) (loaded : HasImage base s.mem)
    (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 n)
    (decoded : instructionAt n = some i)
    (next : step i s = t) (tail : Fetched base t events u) :
    Fetched base s (observe s i :: events) u := by
  apply Fetched.next running
  · unfold fetch
    rw [show memoryImage base s.mem = _ from loaded, pc, BitVec.add_comm base, BitVec.add_sub_cancel]
    simpa [instructionAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)] using decoded
  · rw [next]
    exact tail

theorem write_preserves_image : PreservedImageExpected := by
  intro base m output value loaded apart
  change memoryImage base (m.writeSize .q output value) = _
  change memoryImage base m = _ at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have bound : i < 45 := List.mem_range.mp hi
  exact congrArg UInt8.ofBitVec
    (Quic.Rd8.X86_64.writeOutput_frame m output _ value (fun j hj => apart i j bound hj))

end Quic.Slot.X86_64
