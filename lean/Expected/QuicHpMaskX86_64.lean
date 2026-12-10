import Requirements.QuicHpMask
import X86.Semantics

namespace Quic.HpMask.X86_64
open X86

structure Site where
  offset : Nat
  bytes : List UInt8
  instr : Instr

def callDisplacement : Profile → Val
  | .windowsX86 => -0xa310
  | _ => 0xd5e0

def callBytes : Profile → List UInt8
  | .windowsX86 => [0xe8, 0xf0, 0x5c, 0xff, 0xff]
  | _ => [0xe8, 0xe0, 0xd5, 0, 0]

/-- The bounded decode table for the linked helper, before its alignment padding. -/
def sites (profile : Profile) : List Site :=
[
  ⟨0, [0x53], ⟨.push .q (.reg .rbx), 1⟩⟩,
  ⟨1, [0x55], ⟨.push .q (.reg .rbp), 1⟩⟩,
  ⟨2, [0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩⟩,
  ⟨4, [0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩⟩,
  ⟨6, [0x41, 0x56], ⟨.push .q (.reg .r14), 2⟩⟩,
  ⟨8, [0x41, 0x57], ⟨.push .q (.reg .r15), 2⟩⟩,
  ⟨10, [0x48, 0x81, 0xec, 0x88, 0x0, 0x0, 0x0], ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩⟩,
  ⟨17, [0x48, 0x89, 0xd5], ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩⟩,
  ⟨20, [0x48, 0x8b, 0x6], ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 0 }), 3⟩⟩,
  ⟨23, [0x48, 0x8b, 0x4e, 0x8], ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := 8 }), 4⟩⟩,
  ⟨27, [0x48, 0x89, 0x44, 0x24, 0x70], ⟨.mov .q (.mem { base := some .rsp, disp := 112 }) (.reg .rax), 5⟩⟩,
  ⟨32, [0x48, 0x89, 0x4c, 0x24, 0x78], ⟨.mov .q (.mem { base := some .rsp, disp := 120 }) (.reg .rcx), 5⟩⟩,
  ⟨37, [0xb8, 0x10, 0x0, 0x0, 0x0], ⟨.mov .d (.reg .rax) (.imm 16), 5⟩⟩,
  ⟨42, [0x48, 0x89, 0x44, 0x24, 0x30], ⟨.mov .q (.mem { base := some .rsp, disp := 48 }) (.reg .rax), 5⟩⟩,
  ⟨47, [0x48, 0xc7, 0x44, 0x24, 0x20, 0x28, 0x0, 0x0, 0x0], ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.imm 40), 9⟩⟩,
  ⟨56, [0x48, 0xc7, 0x44, 0x24, 0x28, 0x18, 0x0, 0x0, 0x0], ⟨.mov .q (.mem { base := some .rsp, disp := 40 }) (.imm 24), 9⟩⟩,
  ⟨65, [0x48, 0xc7, 0x44, 0x24, 0x38, 0x0, 0x0, 0x0, 0x0], ⟨.mov .q (.mem { base := some .rsp, disp := 56 }) (.imm 0), 9⟩⟩,
  ⟨74, [0x48, 0xc7, 0x44, 0x24, 0x40, 0x0, 0x0, 0x0, 0x0], ⟨.mov .q (.mem { base := some .rsp, disp := 64 }) (.imm 0), 9⟩⟩,
  ⟨83, [0x48, 0xc7, 0x44, 0x24, 0x48, 0x28, 0x0, 0x0, 0x0], ⟨.mov .q (.mem { base := some .rsp, disp := 72 }) (.imm 40), 9⟩⟩,
  ⟨92, [0x48, 0x8d, 0x74, 0x24, 0x70], ⟨.lea .q .rsi { base := some .rsp, disp := 112 }, 5⟩⟩,
  ⟨97, [0x48, 0x8d, 0x54, 0x24, 0x20], ⟨.lea .q .rdx { base := some .rsp, disp := 32 }, 5⟩⟩,
  ⟨102, [0x48, 0x8d, 0x4c, 0x24, 0x48], ⟨.lea .q .rcx { base := some .rsp, disp := 72 }, 5⟩⟩,
  ⟨107, callBytes profile, ⟨.call (.rel (callDisplacement profile)), 5⟩⟩,
  ⟨112, [0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩⟩,
  ⟨115, [0x75, 0x12], ⟨.jcc .ne 18, 2⟩⟩,
  ⟨117, [0x4c, 0x8b, 0x44, 0x24, 0x60], ⟨.mov .q (.reg .r8) (.mem { base := some .rsp, disp := 96 }), 5⟩⟩,
  ⟨122, [0x48, 0x8b, 0x4c, 0x24, 0x68], ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 104 }), 5⟩⟩,
  ⟨127, [0x4c, 0x89, 0x45, 0x0], ⟨.mov .q (.mem { base := some .rbp, disp := 0 }) (.reg .r8), 4⟩⟩,
  ⟨131, [0x48, 0x89, 0x4d, 0x8], ⟨.mov .q (.mem { base := some .rbp, disp := 8 }) (.reg .rcx), 4⟩⟩,
  ⟨135, [0x48, 0x81, 0xc4, 0x88, 0x0, 0x0, 0x0], ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩⟩,
  ⟨142, [0x41, 0x5f], ⟨.pop .q (.reg .r15), 2⟩⟩,
  ⟨144, [0x41, 0x5e], ⟨.pop .q (.reg .r14), 2⟩⟩,
  ⟨146, [0x41, 0x5d], ⟨.pop .q (.reg .r13), 2⟩⟩,
  ⟨148, [0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩⟩,
  ⟨150, [0x5d], ⟨.pop .q (.reg .rbp), 1⟩⟩,
  ⟨151, [0x5b], ⟨.pop .q (.reg .rbx), 1⟩⟩,
  ⟨152, [0xc3], ⟨.ret, 1⟩⟩
]

def image (profile : Profile) : List UInt8 :=
  (sites profile).flatMap Site.bytes

def fetch (profile : Profile) (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  (sites profile).findSome? fun site =>
    if site.offset == offset && (List.range site.bytes.length).all
      (fun i => s.mem.read (s.rip + BitVec.ofNat 64 i) == site.bytes[i]!.toBitVec)
    then some site.instr else none

inductive Replay (profile : Profile) (base : Val) : Cpu → Nat → Cpu → Prop where
  | done (s : Cpu) : Replay profile base s 0 s
  | step {s t : Cpu} {n : Nat} {instr : Instr} (running : s.ms = none)
      (fetched : fetch profile base s = some instr) (rest : Replay profile base (X86.step instr s) n t) :
      Replay profile base s (n+1) t

end Quic.HpMask.X86_64
