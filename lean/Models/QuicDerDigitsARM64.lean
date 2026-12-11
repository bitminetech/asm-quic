import Arm64.Trusted.ISA.Semantics
import Expected.QuicDerDigitsBaseline

namespace Quic.DerDigits.ARM64
open Arm64
open Quic.Baseline (Address)

def words : List (BitVec 32) :=
  [0xf9400021, 0xd2800003, 0xb4000141, 0x38401404, 0xd100c084, 0xf100249f,
   0x540000a8, 0x8b030863, 0x8b030483, 0xd1000421, 0x17fffff8, 0x92800003,
   0xf9000043, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x1 (.Offset .x1 0), .moveWide .W64 .MOVZ .x3 0 0,
   .cbz .W64 false .x1 40, .ldr .W32 .B8 false .x4 (.PostIndex .x0 1),
   .addSubImm .W64 .SUB .x4 .x4 48 false, .addSubImm .W64 .SUBS .xzr .x4 9 false,
   .bCond .HI 20, .addSubShift .W64 .ADD .x3 .x3 .x3 .LSL 2,
   .addSubShift .W64 .ADD .x3 .x4 .x3 .LSL 1, .addSubImm .W64 .SUB .x1 .x1 1 false,
   .b (-32), .moveWide .W64 .MOVN .x3 0 0, .str .X64 .x3 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def image : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def site (base : Address) (i : Nat) : Address := address base (4 * i)

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := site base i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def observe (inst : Instr) (s : State) : Access :=
  match inst with
  | .ldr _ size _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => ⟨s.pc, none, none⟩

inductive Executes (base : Address) : List Access → State → State → Prop where
  | stop (s : State) : Executes base [] s s
  | next {events : List Access} {s t : State} {inst : Instr}
      (live : s.status = .Running) (loaded : (program base).fetchMem s.mem s.pc = some inst)
      (tail : Executes base events ((program base).evalInst inst s) t) :
      Executes base (observe inst s :: events) s t

def one (base : Address) (i : Fin words.length) (s : State) : State :=
  (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s

end Quic.DerDigits.ARM64
