import X86.Semantics
import Models.QuicHistoryReserveImages

namespace Quic.HistoryReserve.X86_64

open X86
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

/-- Instruction addresses and encodings in the linked history reservation body. -/
def encodings : List (Nat × List UInt8 × Instr) :=
  [(0x0, [0x53], ⟨.push .q (.reg .rbx), 1⟩),
   (0x1, [0x55], ⟨.push .q (.reg .rbp), 1⟩),
   (0x2, [0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩),
   (0x4, [0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩),
   (0x6, [0x41, 0x56], ⟨.push .q (.reg .r14), 2⟩),
   (0x8, [0x41, 0x57], ⟨.push .q (.reg .r15), 2⟩),
   (0xa, [0x48, 0x83, 0xec, 0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   (0xe, [0x49, 0x89, 0xff], ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩),
   (0x11, [0x48, 0x8b, 0x5e, 0x08], ⟨.mov .q (.reg .rbx) (.mem { base := some .rsi, disp := 8 }), 4⟩),
   (0x15, [0x48, 0x85, 0xdb], ⟨.bin .test .q (.reg .rbx) (.reg .rbx), 3⟩),
   (0x18, [0x0f, 0x84, 0x9e, 0x01, 0x00, 0x00], ⟨.jcc .e 414, 6⟩),
   (0x1e, [0x49, 0x3b, 0x9f, 0xb8, 0x03, 0x00, 0x00], ⟨.bin .cmp .q (.reg .rbx) (.mem { base := some .r15, disp := 952 }), 7⟩),
   (0x25, [0x0f, 0x87, 0x95, 0x01, 0x00, 0x00], ⟨.jcc .a 405, 6⟩),
   (0x2b, [0x48, 0x8b, 0x2e], ⟨.mov .q (.reg .rbp) (.mem { base := some .rsi }), 3⟩),
   (0x2e, [0x4c, 0x01, 0xfd], ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩),
   (0x31, [0x4c, 0x8b, 0x85, 0x90, 0x08, 0x00, 0x00], ⟨.mov .q (.reg .r8) (.mem { base := some .rbp, disp := 2192 }), 7⟩),
   (0x38, [0x4d, 0x01, 0xf8], ⟨.bin .add .q (.reg .r8) (.reg .r15), 3⟩),
   (0x3b, [0x4c, 0x8b, 0xa5, 0x98, 0x08, 0x00, 0x00], ⟨.mov .q (.reg .r12) (.mem { base := some .rbp, disp := 2200 }), 7⟩),
   (0x42, [0x49, 0xc1, 0xe4, 0x07], ⟨.shift .shl .q (.reg .r12) (.imm8 7), 4⟩),
   (0x46, [0x4d, 0x01, 0xc4], ⟨.bin .add .q (.reg .r12) (.reg .r8), 3⟩),
   (0x49, [0x4d, 0x8b, 0x2c, 0x24], ⟨.mov .q (.reg .r13) (.mem { base := some .r12 }), 4⟩),
   (0x4d, [0x49, 0x8b, 0x44, 0x24, 0x08], ⟨.mov .q (.reg .rax) (.mem { base := some .r12, disp := 8 }), 5⟩),
   (0x52, [0x48, 0x89, 0x04, 0x24], ⟨.mov .q (.mem { base := some .rsp }) (.reg .rax), 4⟩),
   (0x56, [0x49, 0x8b, 0x44, 0x24, 0x10], ⟨.mov .q (.reg .rax) (.mem { base := some .r12, disp := 16 }), 5⟩),
   (0x5b, [0x48, 0x89, 0x44, 0x24, 0x08], ⟨.mov .q (.mem { base := some .rsp, disp := 8 }) (.reg .rax), 5⟩),
   (0x60, [0x48, 0x8b, 0x0c, 0x24], ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp }), 4⟩),
   (0x64, [0x48, 0x29, 0xc1], ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩),
   (0x67, [0x48, 0x39, 0xcb], ⟨.bin .cmp .q (.reg .rbx) (.reg .rcx), 3⟩),
   (0x6a, [0x0f, 0x86, 0x4c, 0x01, 0x00, 0x00], ⟨.jcc .be 332, 6⟩),
   (0x70, [0x4c, 0x8b, 0x95, 0xa0, 0x08, 0x00, 0x00], ⟨.mov .q (.reg .r10) (.mem { base := some .rbp, disp := 2208 }), 7⟩),
   (0x77, [0x4c, 0x8b, 0x9d, 0xa8, 0x08, 0x00, 0x00], ⟨.mov .q (.reg .r11) (.mem { base := some .rbp, disp := 2216 }), 7⟩),
   (0x7e, [0x49, 0xc1, 0xe2, 0x07], ⟨.shift .shl .q (.reg .r10) (.imm8 7), 4⟩),
   (0x82, [0x4d, 0x01, 0xc2], ⟨.bin .add .q (.reg .r10) (.reg .r8), 3⟩),
   (0x85, [0x4b, 0x8d, 0x04, 0x2f], ⟨.lea .q .rax { base := some .r15, index := some .r13 }, 4⟩),
   (0x89, [0x48, 0x89, 0x44, 0x24, 0x10], ⟨.mov .q (.mem { base := some .rsp, disp := 16 }) (.reg .rax), 5⟩),
   (0x8e, [0x4d, 0x85, 0xdb], ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩),
   (0x91, [0x74, 0x29], ⟨.jcc .e 41, 2⟩),
   (0x93, [0x49, 0x8b, 0x42, 0x10], ⟨.mov .q (.reg .rax) (.mem { base := some .r10, disp := 16 }), 4⟩),
   (0x97, [0x48, 0xc1, 0xe8, 0x18], ⟨.shift .shr .q (.reg .rax) (.imm8 24), 4⟩),
   (0x9b, [0x83, 0xe0, 0x03], ⟨.bin .and .d (.reg .rax) (.imm 3), 3⟩),
   (0x9e, [0x83, 0xf8, 0x03], ⟨.bin .cmp .d (.reg .rax) (.imm 3), 3⟩),
   (0xa1, [0x75, 0x06], ⟨.jcc .ne 6, 2⟩),
   (0xa3, [0x49, 0x8b, 0x52, 0x08], ⟨.mov .q (.reg .rdx) (.mem { base := some .r10, disp := 8 }), 4⟩),
   (0xa7, [0xeb, 0x1e], ⟨.jmp (.rel 30), 2⟩),
   (0xa9, [0x49, 0x81, 0xc2, 0x80, 0x00, 0x00, 0x00], ⟨.bin .add .q (.reg .r10) (.imm 128), 7⟩),
   (0xb0, [0x4d, 0x39, 0xe2], ⟨.bin .cmp .q (.reg .r10) (.reg .r12), 3⟩),
   (0xb3, [0x4d, 0x0f, 0x44, 0xd0], ⟨.cmov .e .q .r10 (.reg .r8), 4⟩),
   (0xb7, [0x49, 0xff, 0xcb], ⟨.un .dec .q (.reg .r11), 3⟩),
   (0xba, [0xeb, 0xd2], ⟨.jmp (.rel (-46)), 2⟩),
   (0xbc, [0x48, 0xc7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem { base := some .rsp, disp := 8 }) (.imm 0), 9⟩),
   (0xc5, [0xeb, 0x20], ⟨.jmp (.rel 32), 2⟩),
   (0xc7, [0x48, 0x83, 0x7c, 0x24, 0x08, 0x00], ⟨.bin .cmp .q (.mem { base := some .rsp, disp := 8 }) (.imm 0), 6⟩),
   (0xcd, [0x74, 0x18], ⟨.jcc .e 24, 2⟩),
   (0xcf, [0x48, 0x8b, 0x44, 0x24, 0x10], ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 16 }), 5⟩),
   (0xd4, [0x48, 0x39, 0x50, 0x08], ⟨.bin .cmp .q (.mem { base := some .rax, disp := 8 }) (.reg .rdx), 4⟩),
   (0xd8, [0x73, 0x0d], ⟨.jcc .ae 13, 2⟩),
   (0xda, [0x48, 0x83, 0x44, 0x24, 0x10, 0x18], ⟨.bin .add .q (.mem { base := some .rsp, disp := 16 }) (.imm 24), 6⟩),
   (0xe0, [0x48, 0xff, 0x4c, 0x24, 0x08], ⟨.un .dec .q (.mem { base := some .rsp, disp := 8 }), 5⟩),
   (0xe5, [0xeb, 0xe0], ⟨.jmp (.rel (-32)), 2⟩),
   (0xe7, [0x48, 0x89, 0xdf], ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩),
   (0xea, [0x48, 0x03, 0x7c, 0x24, 0x08], ⟨.bin .add .q (.reg .rdi) (.mem { base := some .rsp, disp := 8 }), 5⟩),
   (0xef, [0x4c, 0x89, 0x6c, 0x24, 0x18], ⟨.mov .q (.mem { base := some .rsp, disp := 24 }) (.reg .r13), 5⟩),
   (0xf4, [0x48, 0x3b, 0x3c, 0x24], ⟨.bin .cmp .q (.reg .rdi) (.mem { base := some .rsp }), 4⟩),
   (0xf8, [0x76, 0x4d], ⟨.jcc .be 77, 2⟩),
   (0xfa, [0x48, 0x6b, 0xff, 0x18], ⟨.imulr .q .rdi (.reg .rdi) (some 24), 4⟩),
   (0xfe, [0x48, 0x89, 0x7c, 0x24, 0x20], ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.reg .rdi), 5⟩),
   (0x103, [0x4c, 0x89, 0xff], ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩),
   (0x106, [0x48, 0x8d, 0x74, 0x24, 0x20], ⟨.lea .q .rsi { base := some .rsp, disp := 32 }, 5⟩),
   (0x10b, [0x48, 0x8d, 0x54, 0x24, 0x28], ⟨.lea .q .rdx { base := some .rsp, disp := 40 }, 5⟩),
   (0x110, [0xe8, 0x8b, 0xd5, 0xfe, 0xff], ⟨.call (.rel (-76405)), 5⟩),
   (0x115, [0x48, 0x8b, 0x44, 0x24, 0x28], ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 40 }), 5⟩),
   (0x11a, [0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   (0x11d, [0x0f, 0x84, 0x9d, 0x00, 0x00, 0x00], ⟨.jcc .e 157, 6⟩),
   (0x123, [0x48, 0x89, 0x44, 0x24, 0x18], ⟨.mov .q (.mem { base := some .rsp, disp := 24 }) (.reg .rax), 5⟩),
   (0x128, [0x41, 0x8b, 0x4c, 0x07, 0xf0], ⟨.mov .d (.reg .rcx) (.mem { base := some .r15, index := some .rax, disp := (-16) }), 5⟩),
   (0x12d, [0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   (0x132, [0x48, 0xd3, 0xe0], ⟨.shift .shl .q (.reg .rax) .cl, 3⟩),
   (0x135, [0x48, 0x83, 0xe8, 0x10], ⟨.bin .sub .q (.reg .rax) (.imm 16), 4⟩),
   (0x139, [0x31, 0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩),
   (0x13b, [0xb9, 0x18, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rcx) (.imm 24), 5⟩),
   (0x140, [0x48, 0xf7, 0xf1], ⟨.muldiv .div .q (.reg .rcx), 3⟩),
   (0x143, [0x48, 0x89, 0x04, 0x24], ⟨.mov .q (.mem { base := some .rsp }) (.reg .rax), 4⟩),
   (0x147, [0x48, 0x8b, 0x7c, 0x24, 0x18], ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp, disp := 24 }), 5⟩),
   (0x14c, [0x4c, 0x01, 0xff], ⟨.bin .add .q (.reg .rdi) (.reg .r15), 3⟩),
   (0x14f, [0x48, 0x8b, 0x74, 0x24, 0x10], ⟨.mov .q (.reg .rsi) (.mem { base := some .rsp, disp := 16 }), 5⟩),
   (0x154, [0x48, 0x39, 0xfe], ⟨.bin .cmp .q (.reg .rsi) (.reg .rdi), 3⟩),
   (0x157, [0x74, 0x2d], ⟨.jcc .e 45, 2⟩),
   (0x159, [0x48, 0x8b, 0x4c, 0x24, 0x08], ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 8 }), 5⟩),
   (0x15e, [0x48, 0x85, 0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   (0x161, [0x74, 0x23], ⟨.jcc .e 35, 2⟩),
   (0x163, [0x48, 0x8b, 0x06], ⟨.mov .q (.reg .rax) (.mem { base := some .rsi }), 3⟩),
   (0x166, [0x48, 0x8b, 0x56, 0x08], ⟨.mov .q (.reg .rdx) (.mem { base := some .rsi, disp := 8 }), 4⟩),
   (0x16a, [0x4c, 0x8b, 0x46, 0x10], ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 16 }), 4⟩),
   (0x16e, [0x48, 0x89, 0x07], ⟨.mov .q (.mem { base := some .rdi }) (.reg .rax), 3⟩),
   (0x171, [0x48, 0x89, 0x57, 0x08], ⟨.mov .q (.mem { base := some .rdi, disp := 8 }) (.reg .rdx), 4⟩),
   (0x175, [0x4c, 0x89, 0x47, 0x10], ⟨.mov .q (.mem { base := some .rdi, disp := 16 }) (.reg .r8), 4⟩),
   (0x179, [0x48, 0x83, 0xc6, 0x18], ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩),
   (0x17d, [0x48, 0x83, 0xc7, 0x18], ⟨.bin .add .q (.reg .rdi) (.imm 24), 4⟩),
   (0x181, [0x48, 0xff, 0xc9], ⟨.un .dec .q (.reg .rcx), 3⟩),
   (0x184, [0xeb, 0xd8], ⟨.jmp (.rel (-40)), 2⟩),
   (0x186, [0x48, 0x8b, 0x44, 0x24, 0x18], ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 24 }), 5⟩),
   (0x18b, [0x49, 0x89, 0x04, 0x24], ⟨.mov .q (.mem { base := some .r12 }) (.reg .rax), 4⟩),
   (0x18f, [0x48, 0x8b, 0x0c, 0x24], ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp }), 4⟩),
   (0x193, [0x49, 0x89, 0x4c, 0x24, 0x08], ⟨.mov .q (.mem { base := some .r12, disp := 8 }) (.reg .rcx), 5⟩),
   (0x198, [0x48, 0x8b, 0x4c, 0x24, 0x08], ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 8 }), 5⟩),
   (0x19d, [0x49, 0x89, 0x4c, 0x24, 0x10], ⟨.mov .q (.mem { base := some .r12, disp := 16 }) (.reg .rcx), 5⟩),
   (0x1a2, [0x4c, 0x39, 0xe8], ⟨.bin .cmp .q (.reg .rax) (.reg .r13), 3⟩),
   (0x1a5, [0x74, 0x15], ⟨.jcc .e 21, 2⟩),
   (0x1a7, [0x4c, 0x89, 0xef], ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩),
   (0x1aa, [0x48, 0x89, 0x7c, 0x24, 0x30], ⟨.mov .q (.mem { base := some .rsp, disp := 48 }) (.reg .rdi), 5⟩),
   (0x1af, [0x48, 0x8d, 0x74, 0x24, 0x30], ⟨.lea .q .rsi { base := some .rsp, disp := 48 }, 5⟩),
   (0x1b4, [0x4c, 0x89, 0xff], ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩),
   (0x1b7, [0xe8, 0xd4, 0xd5, 0xfe, 0xff], ⟨.call (.rel (-76332)), 5⟩),
   (0x1bc, [0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (0x1be, [0xeb, 0x05], ⟨.jmp (.rel 5), 2⟩),
   (0x1c0, [0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   (0x1c5, [0x48, 0x83, 0xc4, 0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   (0x1c9, [0x41, 0x5f], ⟨.pop .q (.reg .r15), 2⟩),
   (0x1cb, [0x41, 0x5e], ⟨.pop .q (.reg .r14), 2⟩),
   (0x1cd, [0x41, 0x5d], ⟨.pop .q (.reg .r13), 2⟩),
   (0x1cf, [0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   (0x1d1, [0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   (0x1d2, [0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   (0x1d3, [0xc3], ⟨.ret, 1⟩)]

def body : List UInt8 := encodings.flatMap fun (_, bytes, _) => bytes

def addr (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def liveBytes (m : Mem) (a : Val) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (addr a i)))

def fetchBody (base : Val) (s : Cpu) : Option Instr :=
  match encodings.find? (fun row => row.1 == (s.rip - base).toNat) with
  | none => none
  | some (_, bytes, inst) =>
    if liveBytes s.mem s.rip inst.len == bytes then some inst else none

def offsets : List Nat := [0,1,2,4,6,8,10,14,17,21,24,30,37,43,46,49,56,59,66,70,73,77,82,86,91,96,100,103,106,112,119,126,130,133,137,142,145,147,151,155,158,161,163,167,169,176,179,183,186,188,197,199,205,207,212,216,218,224,229,231,234,239,244,248,250,254,259,262,267,272,277,282,285,291,296,301,306,309,313,315,320,323,327,332,335,340,343,345,350,353,355,358,362,366,369,373,377,381,385,388,390,395,399,403,408,413,418,421,423,426,431,436,439,444,446,448,453,457,459,461,463,465,466,467]
def Image (b : Val) (m : Mem) := ∀ j < body.length, m.read (addr b j) = body[j]!.toBitVec

abbrev Access := Val × Nat × Option (Val × Nat) × Option (Val × Nat)

def observe (s : Cpu) (i : Instr) : Access :=
  let next := addr s.rip i.len
  let atPC := fun read write => (s.rip, i.len, read, write)
  match i.op with
  | .push .q _ | .call _ => atPC none (some (s.regs.rsp - 8, 8))
  | .pop .q _ | .ret => atPC (some (s.regs.rsp, 8)) none
  | .mov .q _ (.mem ea) | .bin _ .q _ (.mem ea) | .bin .cmp .q (.mem ea) _ =>
    atPC (some (ea.addr s next, 8)) none
  | .mov .d _ (.mem ea) => atPC (some (ea.addr s next, 4)) none
  | .un .dec .q (.mem ea) | .bin .add .q (.mem ea) _ =>
    atPC (some (ea.addr s next, 8)) (some (ea.addr s next, 8))
  | .mov .q (.mem ea) _ => atPC none (some (ea.addr s next, 8))
  | _ => atPC none none

theorem linkedBytes : Linked.x86Bytes = body ∧ Linked.x86Offsets = offsets := by decide +kernel

end Quic.HistoryReserve.X86_64
