import Arm64.Trusted.ISA.Semantics
import Expected.QuicCertSpkiBaseline

namespace Quic.CertSpki.ARM64
open Arm64
open Quic.Baseline (Address)

def words : List (BitVec 32) :=
  [0xf9400023, 0xd2800004, 0xf101647f, 0x54000361, 0xf9400005, 0xd2826606, 0xf2a0e0c6, 0xf2d0c546, 0xf2f9c906, 0xeb0600bf, 0x54000421, 0xf9400405, 0xd28047a6, 0xf2a0c026, 0xf2c54106, 0xf2e910c6, 0xeb0600bf, 0x54000341, 0xf9400805, 0xd287b9c6, 0xf2a02066, 0xf2c060e6, 0xf2e00846, 0xeb0600bf, 0x54000261, 0x39406005, 0xf10010bf, 0x54000201, 0xd2800024, 0x1400000e, 0xf100a87f, 0x54000181, 0xf9400005, 0xd280a606, 0xf2a060c6, 0xf2cca566, 0xf2e06e06, 0xeb0600bf, 0x540000a1, 0x79401005, 0xf10084bf, 0x54000041, 0xd2800044, 0xf9000044, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x4 0x0000 0,
   .addSubImm .W64 .SUBS .xzr .x3 89 false,
   .bCond .NE 108,
   .ldr .W64 .X64 false .x5 (.Offset .x0 0),
   .moveWide .W64 .MOVZ .x6 0x1330 0,
   .moveWide .W64 .MOVK .x6 0x0706 16,
   .moveWide .W64 .MOVK .x6 0x862a 32,
   .moveWide .W64 .MOVK .x6 0xce48 48,
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .NE 132,
   .ldr .W64 .X64 false .x5 (.Offset .x0 8),
   .moveWide .W64 .MOVZ .x6 0x023d 0,
   .moveWide .W64 .MOVK .x6 0x0601 16,
   .moveWide .W64 .MOVK .x6 0x2a08 32,
   .moveWide .W64 .MOVK .x6 0x4886 48,
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .NE 104,
   .ldr .W64 .X64 false .x5 (.Offset .x0 16),
   .moveWide .W64 .MOVZ .x6 0x3dce 0,
   .moveWide .W64 .MOVK .x6 0x0103 16,
   .moveWide .W64 .MOVK .x6 0x0307 32,
   .moveWide .W64 .MOVK .x6 0x0042 48,
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .NE 76,
   .ldr .W32 .B8 false .x5 (.Offset .x0 24),
   .addSubImm .W64 .SUBS .xzr .x5 4 false,
   .bCond .NE 64,
   .moveWide .W64 .MOVZ .x4 0x0001 0,
   .b 56,
   .addSubImm .W64 .SUBS .xzr .x3 42 false,
   .bCond .NE 48,
   .ldr .W64 .X64 false .x5 (.Offset .x0 0),
   .moveWide .W64 .MOVZ .x6 0x0530 0,
   .moveWide .W64 .MOVK .x6 0x0306 16,
   .moveWide .W64 .MOVK .x6 0x652b 32,
   .moveWide .W64 .MOVK .x6 0x0370 48,
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .NE 20,
   .ldr .W32 .H16 false .x5 (.Offset .x0 8),
   .addSubImm .W64 .SUBS .xzr .x5 33 false,
   .bCond .NE 8,
   .moveWide .W64 .MOVZ .x4 0x0002 0,
   .str .X64 .x4 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0x0000 0,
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

end Quic.CertSpki.ARM64
