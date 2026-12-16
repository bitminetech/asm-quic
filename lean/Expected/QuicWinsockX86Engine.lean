import X86.Semantics
import Expected.QuicWinsockPlan

namespace Quic.Winsock.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access inside)
open Quic.Put24.Contract (Load)
open X86

def decode : List UInt8 → Option Instr
  | [0x48,0x81,0xec,0xc8,0x01,0x00,0x00] => some ⟨.bin .sub .q (.reg .rsp) (.imm 456), 7⟩
  | [0xb9,0x02,0x02,0x00,0x00] => some ⟨.mov .d (.reg .rcx) (.imm 514), 5⟩
  | [0x48,0x8d,0x54,0x24,0x20] => some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0x7a,0x10,0x00,0x00] => some ⟨.call (.rel 4218), 5⟩
  | [0xff,0x25,0xea,0x15,0x00,0x00] => some ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5610})), 6⟩
  | [0x89,0xc0] => some ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x81,0xc4,0xc8,0x01,0x00,0x00] => some ⟨.bin .add .q (.reg .rsp) (.imm 456), 7⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | [0x48,0x83,0xec,0x58] => some ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩
  | [0xc7,0x44,0x24,0x48,0x00,0x00,0x00,0x00] => some ⟨.mov .d (.mem {base := some .rsp, disp := 72}) (.imm 0), 8⟩
  | [0x48,0x8b,0x0f] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩
  | [0xba,0x0c,0x00,0x00,0x98] => some ⟨.mov .d (.reg .rdx) (.imm 0x9800000c), 5⟩
  | [0x4c,0x8d,0x44,0x24,0x48] => some ⟨.lea .q .r8 {base := some .rsp, disp := 72}, 5⟩
  | [0x41,0xb9,0x04,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r9) (.imm 4), 6⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0), 9⟩
  | [0x48,0xc7,0x44,0x24,0x28,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩
  | [0x48,0x8d,0x44,0x24,0x4c] => some ⟨.lea .q .rax {base := some .rsp, disp := 76}, 5⟩
  | [0x48,0x89,0x44,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩
  | [0x48,0xc7,0x44,0x24,0x38,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩
  | [0x48,0xc7,0x44,0x24,0x40,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 0), 9⟩
  | [0xe8,0x2e,0x10,0x00,0x00] => some ⟨.call (.rel 4142), 5⟩
  | [0xff,0x25,0xca,0x15,0x00,0x00] => some ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5578})), 6⟩
  | [0x48,0x89,0x06] => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x83,0xc4,0x58] => some ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩
  | _ => none

def width (k : Service) (off : Nat) : Nat :=
  let m := image .x86 k
  ((m.offsets ++ [m.code.length]).find? (off < ·) |>.getD off) - off

def fetch (s : Cpu) (n : Nat) : Option Instr :=
  decode ((List.range n).map fun j => UInt8.ofBitVec (s.mem.read (plus s.rip j)))

def observe (s : Cpu) (i : Instr) : Event :=
  let nr := plus s.rip i.len
  ⟨s.rip,i.len,match i.op with
    | .call _ => [(.write,s.regs.rsp-8,8)]
    | .jmp (.indirect (.mem ea)) => [(.read,ea.addr s nr,8)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .ret => [(.read,s.regs.rsp,8)]
    | _ => []⟩

def engine (k : Service) (p : Key) : Engine Cpu where
  pc := Cpu.rip
  step s := do
    guard s.ms.isNone
    let n := if s.rip = p.stub then 6 else width k (s.rip-p.entry).toNat
    let i ← fetch s n
    pure (observe s i,step i s)

end Quic.Winsock.X86_64
