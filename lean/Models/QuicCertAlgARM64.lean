import Arm64.Trusted.ISA.Semantics
import Expected.QuicCertAlgBaseline

namespace Quic.CertAlg.ARM64
open Arm64
open Quic.Baseline (Address)

def words : List (BitVec 32) :=
  [0xf9400023, 0xd2800004, 0xf100287f, 0x540001a1, 0xf9400005, 0xd28100c6, 0xf2b0c546, 0xf2d9c906, 0xf2e087a6, 0xeb0600bf, 0x54000221, 0x79401005, 0xf1080cbf, 0x540001c1, 0xd2800024, 0x1400000c, 0xf100147f, 0x54000141, 0xb9400005, 0xd28060c6, 0xf2aca566, 0xeb0600bf, 0x540000a1, 0x39401005, 0xf101c0bf, 0x54000041, 0xd2800044, 0xf9000044, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x4 0 0,
   .addSubImm .W64 .SUBS .xzr .x3 10 false,
   .bCond .NE 52,
   .ldr .W64 .X64 false .x5 (.Offset .x0 0),
   .moveWide .W64 .MOVZ .x6 0x0806 0,
   .moveWide .W64 .MOVK .x6 0x862a 16,
   .moveWide .W64 .MOVK .x6 0xce48 32,
   .moveWide .W64 .MOVK .x6 0x043d 48,
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .NE 68,
   .ldr .W32 .H16 false .x5 (.Offset .x0 8),
   .addSubImm .W64 .SUBS .xzr .x5 0x0203 false,
   .bCond .NE 56,
   .moveWide .W64 .MOVZ .x4 1 0,
   .b 48,
   .addSubImm .W64 .SUBS .xzr .x3 5 false,
   .bCond .NE 40,
   .ldr .W32 .W32 false .x5 (.Offset .x0 0),
   .moveWide .W64 .MOVZ .x6 0x0306 0,
   .moveWide .W64 .MOVK .x6 0x652b 16,
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .NE 20,
   .ldr .W32 .B8 false .x5 (.Offset .x0 4),
   .addSubImm .W64 .SUBS .xzr .x5 0x70 false,
   .bCond .NE 8,
   .moveWide .W64 .MOVZ .x4 2 0,
   .str .X64 .x4 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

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

end Quic.CertAlg.ARM64
