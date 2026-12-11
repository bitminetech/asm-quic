import X86.Semantics

namespace Quic.CrxTouches.X86_64

open X86

def image : List UInt8 :=
  [0x48,0x8b,0x0f,0x4c,0x8b,0x06,0x4c,0x8b,0x4e,0x08,0x48,0x8d,0x7f,0x08,
   0x31,0xc0,0x48,0x85,0xc9,0x74,0x15,0x48,0x8d,0x7f,0x10,0x48,0xff,0xc9,
   0x4c,0x3b,0x4f,0xf0,0x72,0xee,0x4c,0x3b,0x47,0xf8,0x77,0xe8,0xff,0xc0,
   0x48,0x89,0x02,0x31,0xc0,0xc3]

def sites : List Nat := [0,3,6,10,14,16,19,21,25,28,32,34,38,40,42,45,47]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x0f :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩
  | 0x4c :: 0x8b :: 0x06 :: _ => some ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩
  | 0x4c :: 0x8b :: 0x4e :: 0x08 :: _ => some ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 0x48 :: 0x8d :: 0x7f :: 0x08 :: _ => some ⟨.lea .q .rdi {base := some .rdi, disp := 8}, 4⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0x74 :: 0x15 :: _ => some ⟨.jcc .e 21, 2⟩
  | 0x48 :: 0x8d :: 0x7f :: 0x10 :: _ => some ⟨.lea .q .rdi {base := some .rdi, disp := 16}, 4⟩
  | 0x48 :: 0xff :: 0xc9 :: _ => some ⟨.un .dec .q (.reg .rcx), 3⟩
  | 0x4c :: 0x3b :: 0x4f :: 0xf0 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rdi, disp := -16}), 4⟩
  | 0x72 :: 0xee :: _ => some ⟨.jcc .b (-18), 2⟩
  | 0x4c :: 0x3b :: 0x47 :: 0xf8 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, disp := -8}), 4⟩
  | 0x77 :: 0xe8 :: _ => some ⟨.jcc .a (-24), 2⟩
  | 0xff :: 0xc0 :: _ => some ⟨.un .inc .d (.reg .rax), 2⟩
  | 0x48 :: 0x89 :: 0x02 :: _ => some ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def addr (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def HasImage (base : Val) (memory : Mem) : Prop :=
  ∀ i, i < image.length → memory.read (addr base i) = UInt8.toBitVec image[i]!

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode (((List.range image.length).map (fun i => UInt8.ofBitVec (s.mem.read (addr base i)))).drop
    ((s.rip - base).toNat))

inductive Steps (base : Val) : List Nat → Cpu → Cpu → Prop
  | nil (s : Cpu) : Steps base [] s s
  | next {site : Nat} {rest : List Nat} {s t : Cpu} {i : Instr} :
      s.rip = addr base site → s.ms = none → fetch base s = some i →
      Steps base rest (step i s) t → Steps base (site :: rest) s t

end Quic.CrxTouches.X86_64
