import X86.Program

namespace Quic.TPInt.X86_64

open X86

inductive Decoded where
  | instruction (op : Instr)
  | undefined
  deriving DecidableEq

structure Site where
  offset : Nat
  bytes : List UInt8
  decoded : Decoded

/-- Full instruction partition of the exact linked wrapper image, including the three UD2 guards. -/
def sites : List Site :=
  [⟨0x000, [0x53], .instruction ⟨.push .q (.reg .rbx), 1⟩⟩,
   ⟨0x001, [0x55], .instruction ⟨.push .q (.reg .rbp), 1⟩⟩,
   ⟨0x002, [0x41, 0x54], .instruction ⟨.push .q (.reg .r12), 2⟩⟩,
   ⟨0x004, [0x41, 0x55], .instruction ⟨.push .q (.reg .r13), 2⟩⟩,
   ⟨0x006, [0x41, 0x56], .instruction ⟨.push .q (.reg .r14), 2⟩⟩,
   ⟨0x008, [0x41, 0x57], .instruction ⟨.push .q (.reg .r15), 2⟩⟩,
   ⟨0x00a, [0x48, 0x83, 0xec, 0x68], .instruction ⟨.bin .sub .q (.reg .rsp) (.imm 0x68), 4⟩⟩,
   ⟨0x00e, [0x4c, 0x8b, 0x2f], .instruction ⟨.mov .q (.reg .r13) (.mem { base := some .rdi }), 3⟩⟩,
   ⟨0x011, [0x4c, 0x8b, 0x26], .instruction ⟨.mov .q (.reg .r12) (.mem { base := some .rsi }), 3⟩⟩,
   ⟨0x014, [0x4c, 0x8b, 0x32], .instruction ⟨.mov .q (.reg .r14) (.mem { base := some .rdx }), 3⟩⟩,
   ⟨0x017, [0x49, 0x89, 0xcf], .instruction ⟨.mov .q (.reg .r15) (.reg .rcx), 3⟩⟩,
   ⟨0x01a, [0x48, 0x89, 0xf7], .instruction ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩⟩,
   ⟨0x01d, [0x48, 0x8d, 0x74, 0x24, 0x38], .instruction ⟨.lea .q .rsi { base := some .rsp, disp := 0x38 }, 5⟩⟩,
   ⟨0x022, [0xe8, 0xf9, 0xac, 0xff, 0xff], .instruction ⟨.call (.rel (-21255)), 5⟩⟩,
   ⟨0x027, [0x4c, 0x89, 0xee], .instruction ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩⟩,
   ⟨0x02a, [0x48, 0x8d, 0x7c, 0x24, 0x20], .instruction ⟨.lea .q .rdi { base := some .rsp, disp := 0x20 }, 5⟩⟩,
   ⟨0x02f, [0x48, 0x89, 0x74, 0x24, 0x40], .instruction ⟨.mov .q (.mem { base := some .rsp, disp := 0x40 }) (.reg .rsi), 5⟩⟩,
   ⟨0x034, [0x48, 0xc7, 0x44, 0x24, 0x48, 0x08, 0x00, 0x00, 0x00], .instruction ⟨.mov .q (.mem { base := some .rsp, disp := 0x48 }) (.imm 0x8), 9⟩⟩,
   ⟨0x03d, [0x48, 0x89, 0x7c, 0x24, 0x60], .instruction ⟨.mov .q (.mem { base := some .rsp, disp := 0x60 }) (.reg .rdi), 5⟩⟩,
   ⟨0x042, [0x48, 0x8d, 0x7c, 0x24, 0x40], .instruction ⟨.lea .q .rdi { base := some .rsp, disp := 0x40 }, 5⟩⟩,
   ⟨0x047, [0x48, 0x8d, 0x74, 0x24, 0x48], .instruction ⟨.lea .q .rsi { base := some .rsp, disp := 0x48 }, 5⟩⟩,
   ⟨0x04c, [0x48, 0x8d, 0x54, 0x24, 0x50], .instruction ⟨.lea .q .rdx { base := some .rsp, disp := 0x50 }, 5⟩⟩,
   ⟨0x051, [0xe8, 0x0a, 0xad, 0xff, 0xff], .instruction ⟨.call (.rel (-21238)), 5⟩⟩,
   ⟨0x056, [0x85, 0xc0], .instruction ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩⟩,
   ⟨0x058, [0x74, 0x02], .instruction ⟨.jcc .e 2, 2⟩⟩,
   ⟨0x05a, [0x0f, 0x0b], .undefined⟩,
   ⟨0x05c, [0x48, 0x8b, 0x7c, 0x24, 0x60], .instruction ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp, disp := 0x60 }), 5⟩⟩,
   ⟨0x061, [0x48, 0x8d, 0x74, 0x24, 0x58], .instruction ⟨.lea .q .rsi { base := some .rsp, disp := 0x58 }, 5⟩⟩,
   ⟨0x066, [0x48, 0x8b, 0x54, 0x24, 0x50], .instruction ⟨.mov .q (.reg .rdx) (.mem { base := some .rsp, disp := 0x50 }), 5⟩⟩,
   ⟨0x06b, [0x48, 0x89, 0xd1], .instruction ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩⟩,
   ⟨0x06e, [0xf3, 0xa4], .instruction ⟨.repstrop .rep .movs .b, 2⟩⟩,
   ⟨0x070, [0x48, 0x89, 0xf8], .instruction ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩⟩,
   ⟨0x073, [0x48, 0x89, 0xc7], .instruction ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩⟩,
   ⟨0x076, [0x48, 0x8b, 0x74, 0x24, 0x38], .instruction ⟨.mov .q (.reg .rsi) (.mem { base := some .rsp, disp := 0x38 }), 5⟩⟩,
   ⟨0x07b, [0x48, 0x89, 0x74, 0x24, 0x40], .instruction ⟨.mov .q (.mem { base := some .rsp, disp := 0x40 }) (.reg .rsi), 5⟩⟩,
   ⟨0x080, [0x48, 0xc7, 0x44, 0x24, 0x48, 0x08, 0x00, 0x00, 0x00], .instruction ⟨.mov .q (.mem { base := some .rsp, disp := 0x48 }) (.imm 0x8), 9⟩⟩,
   ⟨0x089, [0x48, 0x89, 0x7c, 0x24, 0x60], .instruction ⟨.mov .q (.mem { base := some .rsp, disp := 0x60 }) (.reg .rdi), 5⟩⟩,
   ⟨0x08e, [0x48, 0x8d, 0x7c, 0x24, 0x40], .instruction ⟨.lea .q .rdi { base := some .rsp, disp := 0x40 }, 5⟩⟩,
   ⟨0x093, [0x48, 0x8d, 0x74, 0x24, 0x48], .instruction ⟨.lea .q .rsi { base := some .rsp, disp := 0x48 }, 5⟩⟩,
   ⟨0x098, [0x48, 0x8d, 0x54, 0x24, 0x50], .instruction ⟨.lea .q .rdx { base := some .rsp, disp := 0x50 }, 5⟩⟩,
   ⟨0x09d, [0xe8, 0xbe, 0xac, 0xff, 0xff], .instruction ⟨.call (.rel (-21314)), 5⟩⟩,
   ⟨0x0a2, [0x85, 0xc0], .instruction ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩⟩,
   ⟨0x0a4, [0x74, 0x02], .instruction ⟨.jcc .e 2, 2⟩⟩,
   ⟨0x0a6, [0x0f, 0x0b], .undefined⟩,
   ⟨0x0a8, [0x48, 0x8b, 0x7c, 0x24, 0x60], .instruction ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp, disp := 0x60 }), 5⟩⟩,
   ⟨0x0ad, [0x48, 0x8d, 0x74, 0x24, 0x58], .instruction ⟨.lea .q .rsi { base := some .rsp, disp := 0x58 }, 5⟩⟩,
   ⟨0x0b2, [0x48, 0x8b, 0x54, 0x24, 0x50], .instruction ⟨.mov .q (.reg .rdx) (.mem { base := some .rsp, disp := 0x50 }), 5⟩⟩,
   ⟨0x0b7, [0x48, 0x89, 0xd1], .instruction ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩⟩,
   ⟨0x0ba, [0xf3, 0xa4], .instruction ⟨.repstrop .rep .movs .b, 2⟩⟩,
   ⟨0x0bc, [0x48, 0x89, 0xf8], .instruction ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩⟩,
   ⟨0x0bf, [0x48, 0x89, 0xc7], .instruction ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩⟩,
   ⟨0x0c2, [0x4c, 0x89, 0xe6], .instruction ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩⟩,
   ⟨0x0c5, [0x48, 0x89, 0x74, 0x24, 0x40], .instruction ⟨.mov .q (.mem { base := some .rsp, disp := 0x40 }) (.reg .rsi), 5⟩⟩,
   ⟨0x0ca, [0x48, 0xc7, 0x44, 0x24, 0x48, 0x08, 0x00, 0x00, 0x00], .instruction ⟨.mov .q (.mem { base := some .rsp, disp := 0x48 }) (.imm 0x8), 9⟩⟩,
   ⟨0x0d3, [0x48, 0x89, 0x7c, 0x24, 0x60], .instruction ⟨.mov .q (.mem { base := some .rsp, disp := 0x60 }) (.reg .rdi), 5⟩⟩,
   ⟨0x0d8, [0x48, 0x8d, 0x7c, 0x24, 0x40], .instruction ⟨.lea .q .rdi { base := some .rsp, disp := 0x40 }, 5⟩⟩,
   ⟨0x0dd, [0x48, 0x8d, 0x74, 0x24, 0x48], .instruction ⟨.lea .q .rsi { base := some .rsp, disp := 0x48 }, 5⟩⟩,
   ⟨0x0e2, [0x48, 0x8d, 0x54, 0x24, 0x50], .instruction ⟨.lea .q .rdx { base := some .rsp, disp := 0x50 }, 5⟩⟩,
   ⟨0x0e7, [0xe8, 0x74, 0xac, 0xff, 0xff], .instruction ⟨.call (.rel (-21388)), 5⟩⟩,
   ⟨0x0ec, [0x85, 0xc0], .instruction ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩⟩,
   ⟨0x0ee, [0x74, 0x02], .instruction ⟨.jcc .e 2, 2⟩⟩,
   ⟨0x0f0, [0x0f, 0x0b], .undefined⟩,
   ⟨0x0f2, [0x48, 0x8b, 0x7c, 0x24, 0x60], .instruction ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp, disp := 0x60 }), 5⟩⟩,
   ⟨0x0f7, [0x48, 0x8d, 0x74, 0x24, 0x58], .instruction ⟨.lea .q .rsi { base := some .rsp, disp := 0x58 }, 5⟩⟩,
   ⟨0x0fc, [0x48, 0x8b, 0x54, 0x24, 0x50], .instruction ⟨.mov .q (.reg .rdx) (.mem { base := some .rsp, disp := 0x50 }), 5⟩⟩,
   ⟨0x101, [0x48, 0x89, 0xd1], .instruction ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩⟩,
   ⟨0x104, [0xf3, 0xa4], .instruction ⟨.repstrop .rep .movs .b, 2⟩⟩,
   ⟨0x106, [0x48, 0x89, 0xf8], .instruction ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩⟩,
   ⟨0x109, [0x48, 0x8d, 0x74, 0x24, 0x20], .instruction ⟨.lea .q .rsi { base := some .rsp, disp := 0x20 }, 5⟩⟩,
   ⟨0x10e, [0x48, 0x89, 0xc2], .instruction ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩⟩,
   ⟨0x111, [0x48, 0x29, 0xf2], .instruction ⟨.bin .sub .q (.reg .rdx) (.reg .rsi), 3⟩⟩,
   ⟨0x114, [0xb8, 0x01, 0x00, 0x00, 0x00], .instruction ⟨.mov .d (.reg .rax) (.imm 0x1), 5⟩⟩,
   ⟨0x119, [0x49, 0x39, 0xd6], .instruction ⟨.bin .cmp .q (.reg .r14) (.reg .rdx), 3⟩⟩,
   ⟨0x11c, [0x72, 0x11], .instruction ⟨.jcc .b 17, 2⟩⟩,
   ⟨0x11e, [0x49, 0x89, 0x17], .instruction ⟨.mov .q (.mem { base := some .r15 }) (.reg .rdx), 3⟩⟩,
   ⟨0x121, [0x49, 0x8d, 0x7f, 0x08], .instruction ⟨.lea .q .rdi { base := some .r15, disp := 0x8 }, 4⟩⟩,
   ⟨0x125, [0x48, 0x89, 0xd1], .instruction ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩⟩,
   ⟨0x128, [0xf3, 0xa4], .instruction ⟨.repstrop .rep .movs .b, 2⟩⟩,
   ⟨0x12a, [0x48, 0x89, 0xf8], .instruction ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩⟩,
   ⟨0x12d, [0x31, 0xc0], .instruction ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩⟩,
   ⟨0x12f, [0x48, 0x83, 0xc4, 0x68], .instruction ⟨.bin .add .q (.reg .rsp) (.imm 0x68), 4⟩⟩,
   ⟨0x133, [0x41, 0x5f], .instruction ⟨.pop .q ((.reg .r15)), 2⟩⟩,
   ⟨0x135, [0x41, 0x5e], .instruction ⟨.pop .q ((.reg .r14)), 2⟩⟩,
   ⟨0x137, [0x41, 0x5d], .instruction ⟨.pop .q ((.reg .r13)), 2⟩⟩,
   ⟨0x139, [0x41, 0x5c], .instruction ⟨.pop .q ((.reg .r12)), 2⟩⟩,
   ⟨0x13b, [0x5d], .instruction ⟨.pop .q ((.reg .rbp)), 1⟩⟩,
   ⟨0x13c, [0x5b], .instruction ⟨.pop .q ((.reg .rbx)), 1⟩⟩,
   ⟨0x13d, [0xc3], .instruction ⟨.ret, 1⟩⟩]

def bytes : List UInt8 := sites.flatMap Site.bytes

def decode (input : List UInt8) : Option Decoded :=
  (sites.find? fun site => input.take site.bytes.length == site.bytes).map Site.decoded

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range bytes.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

def fetch (base : Val) (s : Cpu) : Option Decoded :=
  decode ((memoryImage base s.mem).drop ((s.rip-base).toNat))

def FetchExpected : Prop :=
  bytes.length = 318 ∧ sites.length = 88 ∧
  (∀ i : Fin sites.length, let site := sites[i.val]
    decode (bytes.drop site.offset) = some site.decoded) ∧
  ∀ base s (i : Fin sites.length), memoryImage base s.mem = bytes →
    s.rip = base + BitVec.ofNat 64 sites[i.val].offset →
    fetch base s = some sites[i.val].decoded

end Quic.TPInt.X86_64
