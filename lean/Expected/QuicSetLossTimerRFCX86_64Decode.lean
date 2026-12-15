import Expected.QuicSetLossTimerRFCArtifact
import Expected.QuicSetLossTimerX86_64

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86

/-- Local encodings introduced or relocated in the combined RFC timer.
The unchanged encodings retain the pinned timer decoder. -/
def decode : List UInt8 → Option Instr
  | 0xe8 :: 0x00 :: 0xea :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-5632)), 5⟩
  | 0x0f :: 0x85 :: 0x4e :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne (334), 6⟩
  | 0x0f :: 0x83 :: 0x43 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ae (323), 6⟩
  | 0x74 :: 0x3a :: _ => some ⟨.jcc .e (58), 2⟩
  | 0x48 :: 0xf7 :: 0x43 :: 0x48 :: 0x20 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 32), 8⟩
  | 0x75 :: 0x30 :: _ => some ⟨.jcc .ne (48), 2⟩
  | 0x48 :: 0x8b :: 0x83 :: 0x30 :: 0x09 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2352}), 7⟩
  | 0xb9 :: 0x03 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rcx) (.imm 3), 5⟩
  | 0x48 :: 0xf7 :: 0xe1 :: _ => some ⟨.muldiv .mul .q (.reg .rcx), 3⟩
  | 0x48 :: 0x8b :: 0x8b :: 0x38 :: 0x09 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 2360}), 7⟩
  | 0x45 :: 0x31 :: 0xd2 :: _ => some ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
  | 0x48 :: 0x81 :: 0xc1 :: 0xb0 :: 0x04 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .rcx) (.imm 1200), 7⟩
  | 0x49 :: 0x83 :: 0xd2 :: 0x00 :: _ => some ⟨.bin .adc .q (.reg .r10) (.imm 0), 4⟩
  | 0x48 :: 0x39 :: 0xc8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
  | 0x4c :: 0x19 :: 0xd2 :: _ => some ⟨.bin .sbb .q (.reg .rdx) (.reg .r10), 3⟩
  | 0x0f :: 0x82 :: 0x02 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .b (258), 6⟩
  | 0xe8 :: 0x75 :: 0xe9 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-5771)), 5⟩
  | 0xe8 :: 0x77 :: 0xea :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-5513)), 5⟩
  | 0x75 :: 0x6c :: _ => some ⟨.jcc .ne (108), 2⟩
  | 0x75 :: 0x62 :: _ => some ⟨.jcc .ne (98), 2⟩
  | 0x75 :: 0x5b :: _ => some ⟨.jcc .ne (91), 2⟩
  | 0x48 :: 0x83 :: 0xbb :: 0x58 :: 0x03 :: 0x00 :: 0x00 :: 0xff :: _ => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 856}) (.imm (-1)), 8⟩
  | 0xe8 :: 0xf7 :: 0xe9 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-5641)), 5⟩
  | bytes => Quic.SetLossTimer.X86_64.decode bytes

def image : List UInt8 := Artifact.image .linuxX86

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 10, 13, 18, 25, 27, 30, 34, 38, 43, 48, 53, 57, 61, 64, 66, 69, 72, 76, 78, 82, 88, 93, 99, 104, 106, 114, 116, 123, 128, 131, 138, 141, 148, 152, 155, 158, 164, 166, 169, 173, 177, 182, 187, 192, 196, 199, 207, 209, 213, 215, 223, 225, 228, 231, 235, 239, 244, 249, 252, 254, 259, 261, 268, 272, 274, 278, 280, 287, 290, 292, 295, 298, 302, 308, 312, 314, 322, 324, 329, 331, 339, 341, 349, 351, 354, 359, 363, 367, 372, 377, 380, 382, 387, 389, 396, 401, 404, 406, 410, 412, 419, 422, 429, 431, 435, 437, 439, 440, 441]

def instructionWidths : List Nat :=
  (offsets.zip (offsets.drop 1 ++ [image.length])).map fun (start, next) => next - start

def DecodeExpected : Prop :=
  offsets.map (fun offset => (decode (image.drop offset)).map Instr.len) =
    instructionWidths.map some

end Quic.SetLossTimer.RFC9002.X86_64
