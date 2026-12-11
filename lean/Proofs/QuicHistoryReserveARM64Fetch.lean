import Expected.QuicHistoryReserveContract
import Arm64.Trusted.ISA.Semantics

namespace Quic.HistoryReserve.ARM64

open Arm64

def words : List (BitVec 32) :=
  Linked.armOffsets.map fun i =>
    BitVec.ofNat 32 (Linked.armBytes[i]!.toNat +
      256 * Linked.armBytes[i+1]!.toNat +
      65536 * Linked.armBytes[i+2]!.toNat +
      16777216 * Linked.armBytes[i+3]!.toNat)

def program (base : BitVec 64) : Program := Program.ofWords base words

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = words[i.val]

theorem offsets_cover_image :
    Linked.armOffsets = (List.range words.length).map (4 * ·) ∧
    4 * words.length = Linked.armBytes.length := by
  decide +kernel

theorem decodes_lexical_image : (words.map decode).all Option.isSome = true := by
  decide +kernel

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      decode words[i.val] := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word]
  rfl

def nestedBranches (profile : Linked.Profile) : Bool :=
  (Linked.nested profile).all fun call =>
    match decode words[call.offset / 4]! with
    | some (.bl displacement) =>
      Linked.entry profile + BitVec.ofNat 64 call.offset + displacement == call.destination
    | _ => false

theorem linked_calls_decode (profile : Linked.Profile)
    (arm : profile = .linuxArm ∨ profile = .macosArm ∨ profile = .windowsArm) :
    nestedBranches profile = true := by
  rcases arm with rfl | rfl | rfl <;> decide +kernel

theorem fetched_bl {base : BitVec 64} {state : State}
    (image : HasImage base state.mem) (running : state.status = .Running)
    (i : Fin words.length) (pc : state.pc = base + BitVec.ofNat 64 (4 * i.val))
    (delta : BitVec 64) (decodeAtSite : decode words[i.val] = some (.bl delta)) :
    Step (program base) state ((state.writeReg64 .lr (state.pc + 4)).setPC (state.pc + delta)) := by
  change Step (program base) state ((program base).evalInst (.bl delta) state)
  apply Step.exec running
  rw [pc, fetch_instruction image i, decodeAtSite]

end Quic.HistoryReserve.ARM64
