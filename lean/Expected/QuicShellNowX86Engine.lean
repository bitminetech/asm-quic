import Expected.QuicWinsockX86
import Expected.QuicShellNowPlan

namespace Quic.ShellNow.X86_64
open Quic.Baseline
open Quic.Winsock (Engine plus)
open Quic.HeapFree.Registered (Event)
open X86

def decode : List UInt8 → Option Instr
  | [0x48,0x83,0xec,0x38] => some ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
  | [0x48,0x8d,0x4c,0x24,0x20] => some ⟨.lea .q .rcx {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0x72,0x0f,0x00,0x00] => some ⟨.call (.rel 3954), 5⟩
  | [0xff,0x25,0x7a,0x15,0x00,0x00] => some ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5498})), 6⟩
  | [0x48,0x8d,0x4c,0x24,0x28] => some ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩
  | [0xe8,0x78,0x0f,0x00,0x00] => some ⟨.call (.rel 3960), 5⟩
  | [0xff,0x25,0x72,0x15,0x00,0x00] => some ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5490})), 6⟩
  | [0x48,0x8b,0x44,0x24,0x20] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
  | [0xb9,0x40,0x42,0x0f,0x00] => some ⟨.mov .d (.reg .rcx) (.imm 1000000), 5⟩
  | [0x48,0xf7,0xe1] => some ⟨.muldiv .mul .q (.reg .rcx), 3⟩
  | [0x48,0xf7,0x74,0x24,0x28] => some ⟨.muldiv .div .q (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0x48,0x89,0x07] => some ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x83,0xc4,0x38] => some ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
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
    | .muldiv .div .q (.mem ea) => [(.read,ea.addr s nr,8)]
    | .ret => [(.read,s.regs.rsp,8)]
    | _ => []⟩

def engine (p : Key) : Engine Cpu where
  pc := Cpu.rip
  step s := do
    guard s.ms.isNone
    let n := if s.rip = p.stub .counter ∨ s.rip = p.stub .frequency then 6 else width (s.rip-p.entry).toNat
    let i ← fetch s n
    pure (observe s i,step i s)

end Quic.ShellNow.X86_64
