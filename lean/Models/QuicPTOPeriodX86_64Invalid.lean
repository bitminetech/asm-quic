import X86.Semantics
import Requirements.QuicPTOPeriod

namespace Quic.PTOPeriod.X86_64
open X86

/-- x86-64 image covered by the linked byte check. -/
def byteImage : List UInt8 :=
  [0x48, 0x8b, 0x36, 0x48, 0x83, 0xfe, 0x02, 0x77, 0x64, 0x48, 0x8b, 0x87,
   0xe8, 0x08, 0x00, 0x00, 0x49, 0x89, 0xc0, 0x49, 0xc1, 0xe8, 0x3e, 0x75,
   0x54, 0x48, 0xc1, 0xe0, 0x02, 0x41, 0xb8, 0xe8, 0x03, 0x00, 0x00, 0x4c,
   0x39, 0xc0, 0x49, 0x0f, 0x42, 0xc0, 0x48, 0x03, 0x87, 0xe0, 0x08, 0x00,
   0x00, 0x72, 0x3a, 0x48, 0x83, 0xfe, 0x02, 0x75, 0x09, 0x48, 0x03, 0x87,
   0x30, 0x08, 0x00, 0x00, 0x72, 0x2b, 0x48, 0x8b, 0x8f, 0xf8, 0x08, 0x00,
   0x00, 0x41, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x4c, 0x39, 0xc1, 0x49, 0x0f,
   0x47, 0xc8, 0x49, 0x89, 0xc0, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc1, 0x49,
   0xd3, 0xe9, 0x4d, 0x39, 0xc1, 0x75, 0x06, 0x48, 0x89, 0x02, 0x31, 0xc0,
   0xc3, 0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]

/-- Decoder for the encodings on the unknown-space path. -/
def decodeInstruction : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x36 :: _ => some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x83 :: 0xfe :: 0x02 :: _ => some ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩
  | 0x77 :: 0x64 :: _ => some ⟨.jcc .a 100, 2⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decodeInstruction ((memoryImage base s.mem).drop ((s.rip - base).toNat))

def observe (i : Instr) (s : Cpu) : Event :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .mov size _ (.mem ea)
    | .bin _ size _ (.mem ea) => some (ea.addr s next, size.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov size (.mem ea) _ => some (ea.addr s next, size.bytes)
    | _ => none)

inductive Fetched (base : Val) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {instruction : Instr} {rest : List Event}
      (running : s.ms = none)
      (decoded : fetch base s = some instruction)
      (tail : Fetched base (step instruction s) rest t) :
      Fetched base s (observe instruction s :: rest) t

def address (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def arguments (s : Cpu) : Arguments := ⟨s.regs.rdi, s.regs.rsi, s.regs.rdx⟩

def inputs (s : Cpu) : PublicWords := readInputs (s.mem.readSize .q) (arguments s)

structure Entry (base : Val) (s : Cpu) (readable writable executable : Val → Prop) : Prop where
  image : memoryImage base s.mem = byteImage
  live : s.ms = none
  ip : s.rip = base
  codeExtent : base.toNat + byteImage.length ≤ 2^64
  codeExecutable : ∀ i, i < byteImage.length → executable (address base i)
  canonicalCode : ∀ i, i < byteImage.length → canonical (address base i) = true
  canonicalSpace : canonical s.regs.rsi = true
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  connExtent : extent s.regs.rdi connectionSize
  spaceExtent : extent s.regs.rsi 8
  outputExtent : extent s.regs.rdx 8
  stackExtent : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  spaceReadable : ∀ i, i < 8 → readable (address s.regs.rsi i)
  stackReadable : ∀ i, i < 8 → readable (address s.regs.rsp i)
  outputWritable : ∀ i, i < 8 → writable (address s.regs.rdx i)
  connSpace : apart s.regs.rdi connectionSize s.regs.rsi 8
  connOutput : apart s.regs.rdi connectionSize s.regs.rdx 8
  spaceOutput : apart s.regs.rsi 8 s.regs.rdx 8
  stackOutput : apart s.regs.rsp 8 s.regs.rdx 8
  codeOutput : apart base byteImage.length s.regs.rdx 8

def referenceMemory (s : Cpu) : Mem :=
  match (result (inputs s)).2 with
  | some v => s.mem.writeSize .q s.regs.rdx v
  | none => s.mem

def nonvolatile (s : Cpu) := (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def NormalReturn (s t : Cpu) : Prop :=
  t.regs.rax = (result (inputs s)).1 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
  nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def invalidTrace (base : Val) (s : Cpu) : List Event :=
  [(address base 0, some (s.regs.rsi, 8), none),
   (address base 3, none, none),
   (address base 7, none, none),
   (address base 109, none, none),
   (address base 114, some (s.regs.rsp, 8), none)]

end Quic.PTOPeriod.X86_64
