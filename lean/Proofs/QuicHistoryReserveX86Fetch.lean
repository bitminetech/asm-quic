import Expected.QuicHistoryReserveContract
import X86.Semantics

namespace Quic.HistoryReserve.X86_64

open X86

/-- The registered call sites use the x86-64 E8 rel32 encoding. -/
def decodeNearCall : List UInt8 → Option Val
  | 0xe8 :: a :: b :: c :: d :: _ =>
    some ((BitVec.ofNat 32 (a.toNat + 256 * b.toNat + 65536 * c.toNat +
      16777216 * d.toNat)).signExtend 64)
  | _ => none

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range Linked.x86Bytes.length).map fun i =>
    UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def nestedBranches (profile : Linked.Profile) : Bool :=
  (Linked.nested profile).all fun call =>
    let atSite := Linked.x86Bytes.drop call.offset
    match decodeNearCall atSite with
    | none => false
    | some displacement =>
      atSite.take 5 == call.instruction &&
      (atSite.drop 5).take call.continuation.length == call.continuation &&
      Linked.entry profile + BitVec.ofNat 64 call.offset + 5 + displacement == call.destination

theorem linked_calls_decode (profile : Linked.Profile)
    (x86 : profile = .linuxX86 ∨ profile = .macosX86 ∨ profile = .windowsX86) :
    nestedBranches profile = true := by
  rcases x86 with rfl | rfl | rfl <;> decide +kernel

theorem fetched_call (s : Cpu) (base : Val) (offset : Nat) (displacement : Val)
    (image : memoryImage base s.mem = Linked.x86Bytes)
    (decoded : decodeNearCall (Linked.x86Bytes.drop offset) = some displacement)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 offset)
    (target : canonical (base + BitVec.ofNat 64 offset + 5 + displacement) = true) :
    decodeNearCall ((memoryImage base s.mem).drop offset) = some displacement ∧
      step ⟨.call (.rel displacement), 5⟩ s =
        (s.push .q (s.rip + 5)).setRip (s.rip + 5 + displacement) := by
  refine ⟨by simpa only [image] using decoded, ?_⟩
  change (if s.stopped then s else if canonical (s.rip + 5 + displacement) then _ else _) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, pc, target, if_true]
  rfl

end Quic.HistoryReserve.X86_64
