import Expected.QuicStreamFindImages
import X86.Semantics

namespace Quic.StreamFind.X86_64

open X86

def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x87 :: 0xa0 :: 0x03 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 928}), 7⟩
  | 0x48 :: 0x8b :: 0x06 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x8b :: 0x12 :: _ =>
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0xff :: _ =>
    some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | 0x74 :: 0x1a :: _ => some ⟨.jcc .e 26, 2⟩
  | 0x48 :: 0x69 :: 0xc0 :: 0x60 :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.imulr .q .rax (.reg .rax) (some 352), 7⟩
  | 0x4c :: 0x01 :: 0xc0 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
  | 0x4c :: 0x8d :: 0x0c :: 0x07 :: _ =>
    some ⟨.lea .q .r9 {base := some .rdi, index := some .rax}, 4⟩
  | 0x49 :: 0x39 :: 0x51 :: 0x20 :: _ =>
    some ⟨.bin .cmp .q (.mem {base := some .r9, disp := 32}) (.reg .rdx), 4⟩
  | 0x74 :: 0x06 :: _ => some ⟨.jcc .e 6, 2⟩
  | 0x49 :: 0x8b :: 0x41 :: 0x18 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 24}), 4⟩
  | 0xeb :: 0xe0 :: _ => some ⟨.jmp (.rel (-32)), 2⟩
  | 0x48 :: 0x89 :: 0x01 :: _ =>
    some ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def imageInMemory (entry : Val) (memory : Mem) : List UInt8 :=
  (List.range 51).map (fun i => UInt8.ofBitVec (memory.read (entry + BitVec.ofNat 64 i)))

def fetch (entry : Val) (s : Cpu) : Option Instr :=
  decode ((imageInMemory entry s.mem).drop ((s.rip - entry).toNat))

def observe (s : Cpu) (i : Instr) :
    Val × Option (Val × Nat) × Option (Val × Nat) :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .mov size _ (.mem ea) | .bin .cmp size (.mem ea) _ => some (ea.addr s next, size.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov size (.mem ea) _ => some (ea.addr s next, size.bytes)
    | _ => none)

end Quic.StreamFind.X86_64
