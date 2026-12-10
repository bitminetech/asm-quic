import Models.QuicPut16ARM64
import Reference.QuicPut16

namespace Quic.Put16.ARM64

open Arm64

/-- Entry conditions for the scoped ARM64 value-and-frame statement.
The executable image and memory regions are externally established. -/
structure ScopedEntry (base : BitVec 64) (s : State) : Prop where
  running : s.status = .Running
  entryPC : s.pc = base
  image : HasImage base s.mem
  inputAligned : (s.readReg64 .x0).toNat % 8 = 0
  outputAligned : (s.readReg64 .x1).toNat % 8 = 0
  inputExtent : (s.readReg64 .x0).toNat + 8 ≤ 2 ^ 64
  outputExtent : (s.readReg64 .x1).toNat + 2 ≤ 2 ^ 64
  imageExtent : base.toNat + 28 ≤ 2 ^ 64
  readable : s.mem.canRead (s.readReg64 .x0) 8 = true
  writable : s.mem.canWrite (s.readReg64 .x1) 2 = true
  inputOutputDisjoint : ∀ i j, i < 8 → j < 2 →
    s.readReg64 .x0 + BitVec.ofNat 64 i ≠ s.readReg64 .x1 + BitVec.ofNat 64 j
  outputCodeDisjoint : ∀ i j, i < 2 → j < 28 →
    s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

/-- Exact allowed ARM64 final state; all other state components are retained. -/
def expectedState (s : State) : State :=
  let input := s.readReg64 .x0
  let out := s.readReg64 .x1
  let mem := (s.mem.write8 out ((s.mem.read32 input >>> 8).truncate 8)).write8 (out + 1) (s.mem.read8 input)
  (((s.setMem mem).writeReg32 .x2 ((s.mem.read8 input).zeroExtend 32)).writeReg64 .x0 0).setPC (s.readReg64 .lr)

def resultBytes (s : State) (p : BitVec 64) : List UInt8 :=
  [UInt8.ofNat (s.mem.read8 p).toNat, UInt8.ofNat (s.mem.read8 (p + 1)).toNat]

/-- A scoped result statement, not the section-8 `equal` baseline. In
particular it does not by itself establish trace confidentiality or bounds. -/
def ScopedExpected : Prop :=
  ∀ base s, ScopedEntry base s → ∃ final,
    Steps (program base) 7 s final ∧
    resultBytes final (s.readReg64 .x1) =
      (Quic.Put16.reference (UInt64.ofNat (s.mem.read64 (s.readReg64 .x0)).toNat)).toList ∧
    final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = .Running ∧
    (∀ a, a ≠ s.readReg64 .x1 → a ≠ s.readReg64 .x1 + 1 →
      final.mem.read8 a = s.mem.read8 a) ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → final.regs.read i = s.regs.read i)

end Quic.Put16.ARM64
