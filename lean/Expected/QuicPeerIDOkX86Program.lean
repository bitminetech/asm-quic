import Expected.QuicPeerIDOkLinked
import Expected.QuicHeapFreeX86

namespace Quic.PeerIDOk.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.PeerIDOk.Registered

abbrev addr := Quic.HeapFree.X86_64.addr

set_option maxRecDepth 10000

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x81,0xec,0x28,0x01,0x00,0x00] => some ⟨.bin .sub .q (.reg .rsp) (.imm 296), 7⟩
  | [0x4c,0x8b,0xa5,0x38,0x01,0x00,0x00] => some ⟨.mov .q (.reg .r12) (.mem {base := some .rbp, disp := 312}), 7⟩
  | [0x49,0x83,0xfc,0x2a] => some ⟨.bin .cmp .q (.reg .r12) (.imm 42), 4⟩
  | [0x77,0x72] => some ⟨.jcc .a 114, 2⟩
  | [0xc6,0x84,0x24,0xbe,0x00,0x00,0x00,0x00] => some ⟨.mov .b (.mem {base := some .rsp, disp := 190}) (.imm 0), 8⟩
  | [0x44,0x88,0xa4,0x24,0xbf,0x00,0x00,0x00] => some ⟨.mov .b (.mem {base := some .rsp, disp := 191}) (.reg .r12), 8⟩
  | [0x48,0x8d,0xbc,0x24,0xc0,0x00,0x00,0x00] => some ⟨.lea .q .rdi {base := some .rsp, disp := 192}, 8⟩
  | [0x48,0x8d,0xb5,0x40,0x01,0x00,0x00] => some ⟨.lea .q .rsi {base := some .rbp, disp := 320}, 7⟩
  | [0x4c,0x89,0xe2] => some ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩
  | [0x48,0x89,0xf9] => some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩
  | [0x48,0x09,0xf1] => some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩
  | [0xf6,0xc1,0x07] => some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩
  | [0x75,0x33] => some ⟨.jcc .ne 51, 2⟩
  | [0x48,0x89,0x94,0x24,0xf0,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 240}) (.reg .rdx), 8⟩
  | [0x48,0x8d,0x0c,0x17] => some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩
  | [0x48,0x89,0x8c,0x24,0xf8,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 248}) (.reg .rcx), 8⟩
  | [0x48,0x8d,0x94,0x24,0xf0,0x00,0x00,0x00] => some ⟨.lea .q .rdx {base := some .rsp, disp := 240}, 8⟩
  | [0xe8,0x44,0xdb,0xff,0xff] => some ⟨.call (.rel (-9404)), 5⟩
  | [0x48,0x8b,0x94,0x24,0xf0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 240}), 8⟩
  | [0x48,0x8b,0x84,0x24,0xf8,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 248}), 8⟩
  | [0xeb,0x08] => some ⟨.jmp (.rel 8), 2⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x89,0xf8] => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x4d,0x8d,0x6c,0x24,0x02] => some ⟨.lea .q .r13 {base := some .r12, disp := 2}, 5⟩
  | [0xe9,0x94,0x00,0x00,0x00] => some ⟨.jmp (.rel 148), 5⟩
  | [0x4c,0x89,0x64,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r12), 5⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x98,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 152), 9⟩
  | [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩
  | [0x48,0x8d,0x7c,0x24,0x38] => some ⟨.lea .q .rdi {base := some .rsp, disp := 56}, 5⟩
  | [0xe8,0xce,0xda,0xff,0xff] => some ⟨.call (.rel (-9522)), 5⟩
  | [0xc6,0x84,0x24,0xbe,0x00,0x00,0x00,0x12] => some ⟨.mov .b (.mem {base := some .rsp, disp := 190}) (.imm 18), 8⟩
  | [0xc6,0x84,0x24,0xbf,0x00,0x00,0x00,0x20] => some ⟨.mov .b (.mem {base := some .rsp, disp := 191}) (.imm 32), 8⟩
  | [0x48,0x8d,0x7c,0x24,0x20] => some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0xb4,0x24,0xc0,0x00,0x00,0x00] => some ⟨.lea .q .rsi {base := some .rsp, disp := 192}, 8⟩
  | [0xe8,0x42,0x06,0x01,0x00] => some ⟨.call (.rel 67138), 5⟩
  | [0x41,0xbd,0x22,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r13) (.imm 34), 6⟩
  | [0x48,0x8d,0xbc,0x24,0xbe,0x00,0x00,0x00] => some ⟨.lea .q .rdi {base := some .rsp, disp := 190}, 8⟩
  | [0x4c,0x89,0xee] => some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
  | [0x48,0x8d,0x95,0x90,0x02,0x00,0x00] => some ⟨.lea .q .rdx {base := some .rbp, disp := 656}, 7⟩
  | [0x48,0x8b,0x8d,0x88,0x02,0x00,0x00] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 648}), 7⟩
  | [0x48,0x89,0xb4,0x24,0x00,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 256}) (.reg .rsi), 8⟩
  | [0x48,0x89,0x8c,0x24,0x08,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 264}) (.reg .rcx), 8⟩
  | [0x48,0x8d,0xb4,0x24,0x00,0x01,0x00,0x00] => some ⟨.lea .q .rsi {base := some .rsp, disp := 256}, 8⟩
  | [0x48,0x8d,0x8c,0x24,0x08,0x01,0x00,0x00] => some ⟨.lea .q .rcx {base := some .rsp, disp := 264}, 8⟩
  | [0x4c,0x8d,0x84,0x24,0x10,0x01,0x00,0x00] => some ⟨.lea .q .r8 {base := some .rsp, disp := 272}, 8⟩
  | [0xe8,0x46,0xf7,0xff,0xff] => some ⟨.call (.rel (-2234)), 5⟩
  | [0x48,0x8b,0x84,0x24,0x10,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 272}), 8⟩
  | [0x48,0x81,0xc4,0x28,0x01,0x00,0x00] => some ⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩
  | [0x41,0x5f] => some ⟨.pop .q (.reg .r15), 2⟩
  | [0x41,0x5e] => some ⟨.pop .q (.reg .r14), 2⟩
  | [0x41,0x5d] => some ⟨.pop .q (.reg .r13), 2⟩
  | [0x41,0x5c] => some ⟨.pop .q (.reg .r12), 2⟩
  | [0x5d] => some ⟨.pop .q (.reg .rbp), 1⟩
  | [0x5b] => some ⟨.pop .q (.reg .rbx), 1⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | [0xe8,0x22,0x3a,0xff,0xff] => some ⟨.call (.rel (-50654)), 5⟩
  | _ => none

def copyPC (base : Val) := base - 9296
def text (win : Bool) := if win then winX86Image else x86Image
def disp (win : Bool) : Val := if win then -50654 else 67138
def shaPC (win : Bool) (base : Val) := base + 286 + disp win

def width (off : Nat) : Nat :=
  (((x86Sites ++ [x86Image.length]).find? (off < ·)).getD off) - off

def fetch (base : Address) (off : Nat) (s : Cpu) : Option Instr :=
  decode <| (List.range (width off)).map (fun i => UInt8.ofBitVec (s.mem.read (addr base (off + i))))

def observe (s : Cpu) (i : Instr) : Event :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  ⟨s.rip,i.len,match i.op with
    | .call _ | .push .q _ => [(.write,s.regs.rsp-8,8)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [(.read,s.regs.rsi,1),(.write,s.regs.rdi,1)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.PeerIDOk.X86_64
