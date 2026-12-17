import X86.Semantics
import Expected.QuicShellFcntlPlan

namespace Quic.ShellFcntl.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access inside)
open Quic.Put24.Contract (Load)
open X86

def decode : List UInt8 → Option Instr
  | [0x48,0x83,0xec,0x08] => some ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
  | [0x48,0x89,0x34,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩
  | [0x48,0x8b,0x57,0x10] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩
  | [0x48,0x8b,0x77,0x08] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := 8}), 4⟩
  | [0x48,0x8b,0x3f] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}), 3⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0xe8,0x5c,0xa6,0x00,0x00] => some ⟨.call (.rel 42588), 5⟩
  | [0xff,0x25,0x1c,0x76,0x00,0x00] => some ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30236})), 6⟩
  | [0x48,0x8b,0x0c,0x24] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩
  | [0x89,0xc0] => some ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x89,0x01] => some ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩
  | [0x48,0x83,0xc4,0x08] => some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | _ => none

def width (off : Nat) : Nat :=
  let m := image .x86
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

def engine (p : Key) : Engine Cpu where
  pc := Cpu.rip
  step s := do
    guard s.ms.isNone
    let n := if s.rip = p.stub then 6 else width (s.rip-p.entry).toNat
    let i ← fetch s n
    pure (observe s i,step i s)

end Quic.ShellFcntl.X86_64
