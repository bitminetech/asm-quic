import Expected.QuicStreamFindImages
import Models.QuicRd8ARM64

namespace Quic.StreamFind.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf941d004, 0xf9400025, 0xf9400042, 0xd2802c06,
   0xb10004bf, 0x54000100, 0x9b0610a5, 0x8b050007,
   0xf94010e8, 0xeb02011f, 0x54000060, 0xf9400ce5,
   0x17fffff8, 0xf9000065, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 928),
   .ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 1) 0),
   .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0),
   .moveWide .W64 .MOVZ (.gpr 6) 352 0,
   .addSubImm .W64 .ADDS .xzr (.gpr 5) 1 false,
   .bCond .EQ 32,
   .dataProc3 .W64 .MADD (.gpr 5) (.gpr 5) (.gpr 6) (.gpr 4),
   .addSubShift .W64 .ADD (.gpr 7) (.gpr 0) (.gpr 5) .LSL 0,
   .ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 7) 32),
   .addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 2) .LSL 0,
   .bCond .EQ 12,
   .ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 7) 24),
   .b (-32),
   .str .X64 (.gpr 5) (.Offset (.gpr 3) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

def program (base : BitVec 64) : Program := Program.ofWords base words

def executeAt (base : BitVec 64) (i : Fin 16) (s : State) : State :=
  (program base).evalInst (instructions[i.val]'(show i.val < instructions.length from i.isLt)) s

def HasImage (base : BitVec 64) (m : Memory) : Prop :=
  ∀ i : Fin 16,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ m.canExec address 4 = true ∧
      m.read32 address = words[i.val]'(show i.val < words.length from i.isLt)

def reads (events : List Quic.Rd8.TraceEvent) : List (BitVec 64 × Nat) :=
  events.flatMap fun e => e.2.1.toList

def writes (events : List Quic.Rd8.TraceEvent) : List (BitVec 64 × Nat) :=
  events.flatMap fun e => e.2.2.toList

/-- Completion stops on the first arrival at the supplied continuation. -/
def Complete (entry resume : BitVec 64) (s : State) (events : List Quic.Rd8.TraceEvent) (t : State) : Prop :=
  Quic.Rd8.ARM64.Fetched (program entry) s events t ∧ t.pc = resume ∧
    ∀ event ∈ events, event.1 ≠ resume

def saved (s : State) : List (BitVec 64) :=
  [s.regs.read 18, s.regs.read 19, s.regs.read 20, s.regs.read 21, s.regs.read 22, s.regs.read 23,
   s.regs.read 24, s.regs.read 25, s.regs.read 26, s.regs.read 27, s.regs.read 28, s.regs.read 29,
   s.regs.read 30]

def ambient (s : State) : State :=
  {s with regs := RegFile.empty, pc := 0, mem := Memory.empty, pstate := PState.zero}

end Quic.StreamFind.ARM64
