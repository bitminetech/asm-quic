import Arm64.Trusted.ISA.Semantics

namespace Quic.CrxTouches.ARM64

open Arm64

abbrev Word := BitVec 64

/-- The shared function words extracted from all three linked ARM64 profiles. -/
def words : List (BitVec 32) :=
  [0xf8408403, 0xa9401424, 0xd2800001, 0xb4000103, 0xa8c11c06, 0xd1000463,
   0xeb0600bf, 0x54ffff83, 0xeb07009f, 0x54ffff48, 0xd2800021, 0xf9000041,
   0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 0) 8),
   .ldp .W64 false (.gpr 4) (.gpr 5) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 1) 0 0,
   .cbz .W64 false (.gpr 3) 32,
   .ldp .W64 false (.gpr 6) (.gpr 7) (.PostIndex (.gpr 0) 16),
   .addSubImm .W64 .SUB (.gpr 3) (.gpr 3) 1 false,
   .addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0,
   .bCond .CC (-16),
   .addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 7) .LSL 0,
   .bCond .HI (-24),
   .moveWide .W64 .MOVZ (.gpr 1) 1 0,
   .str .X64 (.gpr 1) (.Offset (.gpr 2) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

def program (base : Word) : Program := Program.ofWords base words

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := base + BitVec.ofNat 64 (4 * i.val)
    a.toNat % 4 = 0 ∧ memory.canExec a 4 = true ∧ memory.read32 a = words[i.val]

def reg (s : State) (r : BitVec 5) : Word := s.readReg64 (.gpr r)

def atSite (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

inductive Steps (base : Word) : List Nat → State → State → Prop where
  | nil (s : State) : Steps base [] s s
  | next {i : Nat} {sites : List Nat} {s t u : State} :
      s.pc = atSite base i → Step (program base) s t → Steps base sites t u →
      Steps base (i :: sites) s u

end Quic.CrxTouches.ARM64
