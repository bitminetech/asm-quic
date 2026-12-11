import X86.Semantics

namespace Quic.RingTidy.X86_64

open X86

/-- The linked byte sequences and their reviewed interpreter constructors. -/
def encoding : List (List UInt8 × Instr) :=
  [⟨[0x4c, 0x8b, 0x07], ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩⟩,
   ⟨[0x48, 0x8b, 0x4f, 0x08], ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 8 }), 4⟩⟩,
   ⟨[0x48, 0x8b, 0x57, 0x10], ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi, disp := 16 }), 4⟩⟩,
   ⟨[0x48, 0x85, 0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩⟩,
   ⟨[0x74, 0x27], ⟨.jcc .e 39, 2⟩⟩,
   ⟨[0x48, 0x89, 0xc8], ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩⟩,
   ⟨[0x48, 0xc1, 0xe0, 0x07], ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩⟩,
   ⟨[0x48, 0x01, 0xf0], ⟨.bin .add .q (.reg .rax) (.reg .rsi), 3⟩⟩,
   ⟨[0x48, 0x8b, 0x40, 0x10], ⟨.mov .q (.reg .rax) (.mem { base := some .rax, disp := 16 }), 4⟩⟩,
   ⟨[0x48, 0xa9, 0, 0, 0, 1], ⟨.bin .test .q (.reg .rax) (.imm 0x1000000), 6⟩⟩,
   ⟨[0x75, 0x11], ⟨.jcc .ne 17, 2⟩⟩,
   ⟨[0x48, 0x83, 0xea, 1], ⟨.bin .sub .q (.reg .rdx) (.imm 1), 4⟩⟩,
   ⟨[0x48, 0x83, 0xc1, 1], ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩⟩,
   ⟨[0x4c, 0x39, 0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩⟩,
   ⟨[0x75, 0xd8], ⟨.jcc .ne (-40), 2⟩⟩,
   ⟨[0x31, 0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩⟩,
   ⟨[0xeb, 0xd4], ⟨.jmp (.rel (-44)), 2⟩⟩,
   ⟨[0x48, 0x89, 0x4f, 0x08], ⟨.mov .q (.mem { base := some .rdi, disp := 8 }) (.reg .rcx), 4⟩⟩,
   ⟨[0x48, 0x89, 0x57, 0x10], ⟨.mov .q (.mem { base := some .rdi, disp := 16 }) (.reg .rdx), 4⟩⟩,
   ⟨[0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩⟩,
   ⟨[0xc3], ⟨.ret, 1⟩⟩]

def byteImage : List UInt8 := encoding.flatMap (·.1)
def offsets : List Nat :=
  [0, 3, 7, 11, 14, 16, 19, 23, 26, 30, 36, 38, 42, 46, 49, 51, 53, 55, 59, 63, 65]

def decode (bytes : List UInt8) : Option Instr :=
  (encoding.find? (fun pair => bytes.take pair.1.length == pair.1)).map (·.2)

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i)))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

abbrev TraceEvent := Val × Nat × Option (Val × Nat) × Option (Val × Nat)

def observe (s : Cpu) (i : Instr) : TraceEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip, i.len,
    match i.op with
    | .mov .q _ (.mem ea) => some (ea.addr s next, 8)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov .q (.mem ea) _ => some (ea.addr s next, 8)
    | _ => none)

inductive Fetched (base : Val) : List TraceEvent → Cpu → Cpu → Prop where
  | done (s : Cpu) : Fetched base [] s s
  | next {tail : List TraceEvent} {s t u : Cpu} {i : Instr}
      (running : s.ms = none) (decode : fetch base s = some i)
      (exec : step i s = t) (remaining : Fetched base tail t u) :
      Fetched base (observe s i :: tail) s u

end Quic.RingTidy.X86_64
