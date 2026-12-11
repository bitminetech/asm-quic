import Arm64.Trusted.ISA.Semantics
import Expected.QuicCidPutContract

namespace Quic.CidPut.ARM64

open Arm64 Contract
open Quic.Copy (address)

def words : List (BitVec 32) :=
  [0xf9400023, 0xf9000043, 0xf900045f, 0xf900085f, 0xf9000c5f, 0x91002042,
   0xb40000a3, 0x38401404, 0x38001444, 0xd1000463, 0x17fffffc, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x1 0), .str .X64 .x3 (.Offset .x2 0),
   .str .X64 .xzr (.Offset .x2 8), .str .X64 .xzr (.Offset .x2 16),
   .str .X64 .xzr (.Offset .x2 24), .addSubImm .W64 .ADD .x2 .x2 8 false,
   .cbz .W64 false .x3 20, .ldr .W32 .B8 false .x4 (.PostIndex .x0 1),
   .str .B8 .x4 (.PostIndex .x2 1), .addSubImm .W64 .SUB .x3 .x3 1 false,
   .b (-16), .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def image : List UInt8 :=
  words.flatMap fun (w : BitVec 32) => (List.range 4).map fun i => UInt8.ofBitVec ((w >>> (8 * i)).setWidth 8)

def program (base : BitVec 64) : Program := Program.ofWords base words

def site (base : BitVec 64) (i : Nat) : BitVec 64 := address base (4 * i)

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := site base i.val
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[i.val]

def observation (inst : Instr) (s : State) : Access :=
  match inst with
  | .ldr _ size _ _ mode =>
      ⟨s.pc, 4, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode =>
      ⟨s.pc, 4, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => ⟨s.pc, 4, none, none⟩

inductive Executes (base : BitVec 64) : List Access → State → State → Prop where
  | stop (s : State) : Executes base [] s s
  | next {events : List Access} {s t : State} {inst : Instr}
      (live : s.status = .Running) (loaded : (program base).fetchMem s.mem s.pc = some inst)
      (tail : Executes base events ((program base).evalInst inst s) t) :
      Executes base (observation inst s :: events) s t

end Quic.CidPut.ARM64
