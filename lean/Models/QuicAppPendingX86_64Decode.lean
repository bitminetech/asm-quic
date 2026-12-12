import X86.Semantics
import Models.QuicAppPendingLinked

namespace Quic.AppPending.X86_64

open X86

set_option maxRecDepth 12000

/-- Decoder for the encodings present in the linked AppPending leaf. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x36 :: _ =>
      some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x01 :: 0xfe :: _ =>
      some ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩
  | 0x48 :: 0x8b :: 0x12 :: _ =>
      some ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩
  | 0x48 :: 0x85 :: 0xd2 :: _ =>
      some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x74 :: 0x1e :: _ =>
      some ⟨.jcc .e 30, 2⟩
  | 0x48 :: 0x83 :: 0x7e :: 0x08 :: 0x02 :: _ =>
      some ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 8 }) (.imm 2), 5⟩
  | 0x0f :: 0x85 :: 0xfb :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .ne 251, 6⟩
  | 0x48 :: 0x8b :: 0x86 :: 0x38 :: 0x05 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 1336 }), 7⟩
  | 0x83 :: 0xe0 :: 0x06 :: _ =>
      some ⟨.bin .and .d (.reg .rax) (.imm 6), 3⟩
  | 0x83 :: 0xf8 :: 0x02 :: _ =>
      some ⟨.bin .cmp .d (.reg .rax) (.imm 2), 3⟩
  | 0x0f :: 0x85 :: 0xe8 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .ne 232, 6⟩
  | 0x48 :: 0xf7 :: 0x46 :: 0x48 :: 0xc0 :: 0x61 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .q (.mem { base := some .rsi, disp := 72 }) (.imm 25024), 8⟩
  | 0x0f :: 0x85 :: 0xd0 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .ne 208, 6⟩
  | 0x48 :: 0x83 :: 0xbe :: 0xe0 :: 0x00 :: 0x00 :: 0x00 :: 0xff :: _ =>
      some ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 224 }) (.imm (-1)), 8⟩
  | 0x0f :: 0x85 :: 0xc2 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .ne 194, 6⟩
  | 0x48 :: 0x03 :: 0xbf :: 0xa0 :: 0x03 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .add .q (.reg .rdi) (.mem { base := some .rdi, disp := 928 }), 7⟩
  | 0x4c :: 0x8b :: 0x86 :: 0x88 :: 0x08 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 2184 }), 7⟩
  | 0x49 :: 0x83 :: 0xf8 :: 0xff :: _ =>
      some ⟨.bin .cmp .q (.reg .r8) (.imm (-1)), 4⟩
  | 0x0f :: 0x84 :: 0xb4 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .e 180, 6⟩
  | 0x4d :: 0x69 :: 0xc8 :: 0x60 :: 0x01 :: 0x00 :: 0x00 :: _ =>
      some ⟨.imulr .q .r9 (.reg .r8) (some 352), 7⟩
  | 0x49 :: 0x01 :: 0xf9 :: _ =>
      some ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
  | 0x4d :: 0x8b :: 0x41 :: 0x18 :: _ =>
      some ⟨.mov .q (.reg .r8) (.mem { base := some .r9, disp := 24 }), 4⟩
  | 0x49 :: 0x83 :: 0x79 :: 0x20 :: 0xff :: _ =>
      some ⟨.bin .cmp .q (.mem { base := some .r9, disp := 32 }) (.imm (-1)), 5⟩
  | 0x74 :: 0xe1 :: _ =>
      some ⟨.jcc .e (-31), 2⟩
  | 0x4d :: 0x8b :: 0x51 :: 0x30 :: _ =>
      some ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 48 }), 4⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x00 :: 0x06 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 1536), 7⟩
  | 0x0f :: 0x85 :: 0x84 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .ne 132, 6⟩
  | 0x74 :: 0x54 :: _ =>
      some ⟨.jcc .e 84, 2⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x00 :: 0x10 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 4096), 7⟩
  | 0x74 :: 0x09 :: _ =>
      some ⟨.jcc .e 9, 2⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x00 :: 0x01 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 256), 7⟩
  | 0x74 :: 0x6d :: _ =>
      some ⟨.jcc .e 109, 2⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x00 :: 0x08 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 2048), 7⟩
  | 0x75 :: 0xb0 :: _ =>
      some ⟨.jcc .ne (-80), 2⟩
  | 0x41 :: 0xf6 :: 0x81 :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: 0xff :: _ =>
      some ⟨.bin .test .b (.mem { base := some .r9, disp := 128 }) (.imm (-1)), 8⟩
  | 0x75 :: 0x5a :: _ =>
      some ⟨.jcc .ne 90, 2⟩
  | 0x4d :: 0x8b :: 0x59 :: 0x68 :: _ =>
      some ⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := 104 }), 4⟩
  | 0x4d :: 0x3b :: 0x59 :: 0x60 :: _ =>
      some ⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 96 }), 4⟩
  | 0x74 :: 0x1a :: _ =>
      some ⟨.jcc .e 26, 2⟩
  | 0x77 :: 0x9a :: _ =>
      some ⟨.jcc .a (-102), 2⟩
  | 0x4d :: 0x3b :: 0x59 :: 0x78 :: _ =>
      some ⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 120 }), 4⟩
  | 0x73 :: 0x94 :: _ =>
      some ⟨.jcc .ae (-108), 2⟩
  | 0x48 :: 0x8b :: 0x86 :: 0x48 :: 0x08 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 2120 }), 7⟩
  | 0x48 :: 0x3b :: 0x86 :: 0x40 :: 0x08 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 2112 }), 7⟩
  | 0x72 :: 0x38 :: _ =>
      some ⟨.jcc .b 56, 2⟩
  | 0xeb :: 0x82 :: _ =>
      some ⟨.jmp (.rel (-126)), 2⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 128), 7⟩
  | 0x75 :: 0x2d :: _ =>
      some ⟨.jcc .ne 45, 2⟩
  | 0xeb :: 0x1d :: _ =>
      some ⟨.jmp (.rel 29), 2⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x80 :: 0x10 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 4224), 7⟩
  | 0x75 :: 0x22 :: _ =>
      some ⟨.jcc .ne 34, 2⟩
  | 0x75 :: 0x18 :: _ =>
      some ⟨.jcc .ne 24, 2⟩
  | 0x72 :: 0x0e :: _ =>
      some ⟨.jcc .b 14, 2⟩
  | 0x41 :: 0x83 :: 0xe2 :: 0x30 :: _ =>
      some ⟨.bin .and .d (.reg .r10) (.imm 48), 4⟩
  | 0x41 :: 0x83 :: 0xfa :: 0x10 :: _ =>
      some ⟨.bin .cmp .d (.reg .r10) (.imm 16), 4⟩
  | 0x0f :: 0x85 :: 0x4c :: 0xff :: 0xff :: 0xff :: _ =>
      some ⟨.jcc .ne (-180), 6⟩
  | 0x48 :: 0xc7 :: 0x01 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.mem { base := some .rcx }) (.imm 1), 7⟩
  | 0x31 :: 0xc0 :: _ =>
      some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ =>
      some ⟨.ret, 1⟩
  | 0x48 :: 0xc7 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.mem { base := some .rcx }) (.imm 0), 7⟩
  | _ => none

def image : List UInt8 := Linked.x86_64

def sites : List Nat :=
  [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72,
   79, 86, 90, 96, 103, 106, 110, 115, 117, 121, 128, 134, 137, 139, 146, 148,
   155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194, 201, 208, 210, 212,
   219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260, 266, 273, 275, 276,
   283, 285]

def widths : List Nat :=
  [3, 3, 3, 3, 2, 5, 6, 7, 3, 3, 6, 8, 6, 8, 6, 7,
   7, 4, 6, 7, 3, 4, 5, 2, 4, 7, 6, 3, 2, 7, 2, 7,
   2, 7, 2, 8, 2, 4, 4, 2, 2, 4, 2, 7, 7, 2, 2, 7,
   2, 2, 7, 2, 8, 2, 4, 4, 2, 4, 4, 6, 7, 2, 1, 7,
   2, 1]

def address (base : Val) (off : Nat) : Val := base + BitVec.ofNat 64 off

def Loaded (base : Val) (mem : Mem) : Prop :=
  ∀ i, i < image.length → mem.read (address base i) = image[i]!.toBitVec

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode (((List.range image.length).map
    (fun i => UInt8.ofBitVec (s.mem.read (address base i)))).drop ((s.rip - base).toNat))

/-- Fetch exactly the encoded width of an instruction at a linked site. -/
def fetchInstruction (base : Val) (s : Cpu) : Option Instr :=
  let width := widths[sites.idxOf (s.rip - base).toNat]!
  decode ((List.range width).map (fun i => UInt8.ofBitVec (s.mem.read (address s.rip i))))

end Quic.AppPending.X86_64
