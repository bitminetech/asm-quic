import X86.Semantics
import Expected.QuicEqualBaseline

namespace Quic.Equal.X86_64
open X86

def image : List UInt8 :=
  [0x48, 0x8b, 0x12, 0x41, 0xb8, 0x0, 0x0, 0x0, 0x0, 0x48, 0x85, 0xd2,
   0x74, 0x18, 0xf, 0xb6, 0x7, 0x44, 0xf, 0xb6, 0xe, 0x44, 0x31, 0xc8,
   0x41, 0x9, 0xc0, 0x48, 0xff, 0xc7, 0x48, 0xff, 0xc6, 0x48, 0xff, 0xca,
   0xeb, 0xe3, 0xb8, 0x0, 0x0, 0x0, 0x0, 0x41, 0x83, 0xf8, 0x0, 0xf,
   0x94, 0xc0, 0x48, 0x89, 0x1, 0x41, 0xb8, 0x0, 0x0, 0x0, 0x0, 0x41,
   0xb9, 0x0, 0x0, 0x0, 0x0, 0x29, 0xc0, 0xc3]

private def opcodeTable : List (List UInt8 × Instr) :=
[  ([0x48, 0x8b, 0x12], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩),
  ([0x41, 0xb8, 0x0, 0x0, 0x0, 0x0], ⟨.mov .d (.reg .r8) (.imm 0), 6⟩),
  ([0x48, 0x85, 0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
  ([0x74, 0x18], ⟨.jcc .e 24, 2⟩),
  ([0xf, 0xb6, 0x7], ⟨.movx .zero .d .b .rax (.mem {base := some .rdi}), 3⟩),
  ([0x44, 0xf, 0xb6, 0xe], ⟨.movx .zero .d .b .r9 (.mem {base := some .rsi}), 4⟩),
  ([0x44, 0x31, 0xc8], ⟨.bin .xor .d (.reg .rax) (.reg .r9), 3⟩),
  ([0x41, 0x9, 0xc0], ⟨.bin .or .d (.reg .r8) (.reg .rax), 3⟩),
  ([0x48, 0xff, 0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩),
  ([0x48, 0xff, 0xc6], ⟨.un .inc .q (.reg .rsi), 3⟩),
  ([0x48, 0xff, 0xca], ⟨.un .dec .q (.reg .rdx), 3⟩),
  ([0xeb, 0xe3], ⟨.jmp (.rel (-29)), 2⟩),
  ([0xb8, 0x0, 0x0, 0x0, 0x0], ⟨.mov .d (.reg .rax) (.imm 0), 5⟩),
  ([0x41, 0x83, 0xf8, 0x0], ⟨.bin .cmp .d (.reg .r8) (.imm 0), 4⟩),
  ([0xf, 0x94, 0xc0], ⟨.setcc .e (.reg .rax), 3⟩),
  ([0x48, 0x89, 0x1], ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩),
  ([0x41, 0xb9, 0x0, 0x0, 0x0, 0x0], ⟨.mov .d (.reg .r9) (.imm 0), 6⟩),
  ([0x29, 0xc0], ⟨.bin .sub .d (.reg .rax) (.reg .rax), 2⟩),
  ([0xc3], ⟨.ret, 1⟩)
]

def decode (bytes : List UInt8) : Option Instr :=
  (opcodeTable.find? (fun row => row.1 == bytes)).map Prod.snd

def widthAt : Nat → Nat
  | 0 => 3
  | 3 => 6
  | 9 => 3
  | 12 => 2
  | 14 => 3
  | 17 => 4
  | 21 => 3
  | 24 => 3
  | 27 => 3
  | 30 => 3
  | 33 => 3
  | 36 => 2
  | 38 => 5
  | 43 => 4
  | 47 => 3
  | 50 => 3
  | 53 => 6
  | 59 => 6
  | 65 => 2
  | 67 => 1
  | _ => 0

def HasImage (base : Address) (mem : Mem) : Prop :=
  ∀ i, i < image.length → mem.read (address base i) = image[i]!.toBitVec

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let width := widthAt (s.rip - base).toNat
  decode ((List.range width).map (fun i => UInt8.ofBitVec (s.mem.read (address s.rip i))))

def observation (op : Instr) (s : Cpu) : Registered.Event :=
  let next := address s.rip op.len
  match op.op with
  | .mov .q (.reg _) (.mem a) => ⟨s.rip, op.len, some (a.addr s next, 8), none⟩
  | .movx .zero .d .b _ (.mem a) => ⟨s.rip, op.len, some (a.addr s next, 1), none⟩
  | .mov .q (.mem a) (.reg _) => ⟨s.rip, op.len, none, some (a.addr s next, 8)⟩
  | .ret => ⟨s.rip, op.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, op.len, none, none⟩

inductive Executes (base : Address) : List Registered.Event → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Executes base [] s s
  | next {events : List Registered.Event} {s t : Cpu} {op : Instr}
      (live : s.ms = none) (fetched : fetch base s = some op)
      (tail : Executes base events (step op s) t) :
      Executes base (observation op s :: events) s t

end Quic.Equal.X86_64
