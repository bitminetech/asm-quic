import Expected.QuicShellClosePlan
import X86.Semantics

namespace Quic.ShellClose.X86_64
open X86
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)

inductive Decoded where
  | syscall
  | ordinary (instr : Instr)

def decode : List UInt8 → Option Decoded
  | [0x0f,0x05] => some .syscall
  | [0x53] => some (.ordinary ⟨.push .q (.reg .rbx), 1⟩)
  | [0x55] => some (.ordinary ⟨.push .q (.reg .rbp), 1⟩)
  | [0x41,0x54] => some (.ordinary ⟨.push .q (.reg .r12), 2⟩)
  | [0x41,0x55] => some (.ordinary ⟨.push .q (.reg .r13), 2⟩)
  | [0x41,0x56] => some (.ordinary ⟨.push .q (.reg .r14), 2⟩)
  | [0x41,0x57] => some (.ordinary ⟨.push .q (.reg .r15), 2⟩)
  | [0x48,0x83,0xec,0x08] => some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩)
  | [0x49,0x89,0xfc] => some (.ordinary ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩)
  | [0x8b,0x6f,0x08] => some (.ordinary ⟨.mov .d (.reg .rbp) (.mem {base := some .rdi, disp := 8}), 3⟩)
  | [0x48,0x8d,0x5f,0x10] => some (.ordinary ⟨.lea .q .rbx {base := some .rdi, disp := 16}, 4⟩)
  | [0x85,0xed] => some (.ordinary ⟨.bin .test .d (.reg .rbp) (.reg .rbp), 2⟩)
  | [0x74,0x16] => some (.ordinary ⟨.jcc .e 22, 2⟩)
  | [0x48,0x8b,0x3b] => some (.ordinary ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩)
  | [0xb8,0x03,0x00,0x00,0x00] => some (.ordinary ⟨.mov .d (.reg .rax) (.imm 3), 5⟩)
  | [0x48,0x89,0x43,0x08] => some (.ordinary ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩)
  | [0x48,0x83,0xc3,0x28] => some (.ordinary ⟨.bin .add .q (.reg .rbx) (.imm 40), 4⟩)
  | [0xff,0xcd] => some (.ordinary ⟨.un .dec .d (.reg .rbp), 2⟩)
  | [0x75,0xea] => some (.ordinary ⟨.jcc .ne (-22), 2⟩)
  | [0x31,0xc0] => some (.ordinary ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)
  | [0x49,0x89,0x44,0x24,0x08] => some (.ordinary ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rax), 5⟩)
  | [0x48,0x83,0xc4,0x08] => some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩)
  | [0x41,0x5f] => some (.ordinary ⟨.pop .q (.reg .r15), 2⟩)
  | [0x41,0x5e] => some (.ordinary ⟨.pop .q (.reg .r14), 2⟩)
  | [0x41,0x5d] => some (.ordinary ⟨.pop .q (.reg .r13), 2⟩)
  | [0x41,0x5c] => some (.ordinary ⟨.pop .q (.reg .r12), 2⟩)
  | [0x5d] => some (.ordinary ⟨.pop .q (.reg .rbp), 1⟩)
  | [0x5b] => some (.ordinary ⟨.pop .q (.reg .rbx), 1⟩)
  | [0xc3] => some (.ordinary ⟨.ret, 1⟩)
  | [0x74,0x13] => some (.ordinary ⟨.jcc .e 19, 2⟩)
  | [0xe8,0xd6,0xa0,0x00,0x00] => some (.ordinary ⟨.call (.rel 41174), 5⟩)
  | [0x89,0x43,0x08] => some (.ordinary ⟨.mov .d (.mem {base := some .rbx, disp := 8}) (.reg .rax), 3⟩)
  | [0x75,0xed] => some (.ordinary ⟨.jcc .ne (-19), 2⟩)
  | [0xff,0x25,0x08,0x76,0x00,0x00] => some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30216})), 6⟩)
  | [0x48,0x83,0xec,0x28] => some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩)
  | [0x74,0x1b] => some (.ordinary ⟨.jcc .e 27, 2⟩)
  | [0x48,0x8b,0x0b] => some (.ordinary ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx}), 3⟩)
  | [0xe8,0x0c,0x0b,0x00,0x00] => some (.ordinary ⟨.call (.rel 2828), 5⟩)
  | [0xe8,0x14,0x0b,0x00,0x00] => some (.ordinary ⟨.call (.rel 2836), 5⟩)
  | [0x89,0x43,0x0c] => some (.ordinary ⟨.mov .d (.mem {base := some .rbx, disp := 12}) (.reg .rax), 3⟩)
  | [0x75,0xe5] => some (.ordinary ⟨.jcc .ne (-27), 2⟩)
  | [0x48,0x83,0xc4,0x28] => some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩)
  | [0xff,0x25,0x6a,0x15,0x00,0x00] => some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5482})), 6⟩)
  | [0xff,0x25,0x32,0x15,0x00,0x00] => some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5426})), 6⟩)
  | _ => none

def width (a : Profile) (off : Nat) : Nat :=
  let m := image a
  ((m.offsets ++ [m.code.length]).find? (off < ·) |>.getD off) - off

def fetch (s : Cpu) (n : Nat) : Option Decoded :=
  decode ((List.range n).map fun j => UInt8.ofBitVec (s.mem.read (plus s.rip j)))

def observe (s : Cpu) (i : Instr) : Event :=
  let nr := plus s.rip i.len
  ⟨s.rip,i.len,match i.op with
    | .call _ | .push .q _ => [(.write,s.regs.rsp-8,8)]
    | .jmp (.indirect (.mem ea)) => [(.read,ea.addr s nr,8)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

def advance (a : Profile) (p : Key) (s : Cpu) : Option (Move Cpu) := do
  guard s.ms.isNone
  if platform a != .linux && s.rip == p.closeAPI then
    return .native none (.close (if platform a = .windows then s.regs.rcx else s.regs.rdi))
  if platform a == .windows && s.rip == p.cleanupAPI then
    return .native none .cleanup
  let n := if (image a).imports.any (fun t => t.thunk+p.slide == s.rip) then 6
           else width a (s.rip-p.entry).toNat
  match ← fetch s n with
  | .ordinary i => return .cpu (observe s i) (X86.step i s)
  | .syscall =>
    guard (platform a == .linux && s.regs.rax == 3)
    return .native (some ⟨s.rip,2,[]⟩) (.close s.regs.rdi)

end Quic.ShellClose.X86_64
