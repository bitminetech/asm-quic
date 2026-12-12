import Expected.QuicIdleResetArithmetic
import Expected.QuicIdleResetLinked
import Expected.QuicPTOPeriodUncappedX86_64Equal

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (Event apart extent connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriodUncapped.X86_64 (address)

def byteImage : List UInt8 := Linked.byteImage .linuxX86

/-- Decode every instruction in the independently bound idle reset byte image. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: 0x38 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
  | 0x48 :: 0x89 :: 0x3c :: 0x24 :: _ => some ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdi), 4⟩
  | 0x48 :: 0x89 :: 0x74 :: 0x24 :: 0x08 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 8 }) (.reg .rsi), 5⟩
  | 0x48 :: 0x89 :: 0x54 :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 16 }) (.reg .rdx), 5⟩
  | 0x48 :: 0x8b :: 0x8f :: 0x10 :: 0x09 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 2320 }), 7⟩
  | 0x48 :: 0x8b :: 0x87 :: 0xf8 :: 0x07 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 2040 }), 7⟩
  | 0x49 :: 0xb8 :: 0xef :: 0xa7 :: 0xc6 :: 0x4b :: 0x37 :: 0x89 :: 0x41 :: 0x00 :: _ => some ⟨.mov .q (.reg .r8) (.imm 18446744073709551), 10⟩
  | 0x4c :: 0x39 :: 0xc0 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
  | 0x77 :: 0x09 :: _ => some ⟨.jcc .a 9, 2⟩
  | 0x48 :: 0x69 :: 0xc0 :: 0xe8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.imulr .q .rax (.reg .rax) (some 1000), 7⟩
  | 0xeb :: 0x07 :: _ => some ⟨.jmp (.rel 7), 2⟩
  | 0x48 :: 0xc7 :: 0xc0 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0x74 :: 0x0e :: _ => some ⟨.jcc .e 14, 2⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x48 :: 0x0f :: 0x44 :: 0xc1 :: _ => some ⟨.cmov .e .q .rax (.reg .rcx), 4⟩
  | 0x48 :: 0x39 :: 0xc8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
  | 0x48 :: 0x0f :: 0x47 :: 0xc1 :: _ => some ⟨.cmov .a .q .rax (.reg .rcx), 4⟩
  | 0x74 :: 0x59 :: _ => some ⟨.jcc .e 89, 2⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x18 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 24 }) (.reg .rax), 5⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x20 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.imm 2), 9⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x20 :: _ => some ⟨.lea .q .rsi { base := some .rsp, disp := 32 }, 5⟩
  | 0x48 :: 0x8d :: 0x54 :: 0x24 :: 0x28 :: _ => some ⟨.lea .q .rdx { base := some .rsp, disp := 40 }, 5⟩
  | 0xe8 :: 0x8c :: 0xfc :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-884)), 5⟩
  | 0x75 :: 0x2e :: _ => some ⟨.jcc .ne 46, 2⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x28 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 40 }), 5⟩
  | 0x49 :: 0x89 :: 0xc0 :: _ => some ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  | 0x4c :: 0x01 :: 0xc0 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
  | 0x72 :: 0x21 :: _ => some ⟨.jcc .b 33, 2⟩
  | 0x72 :: 0x1c :: _ => some ⟨.jcc .b 28, 2⟩
  | 0x48 :: 0x8b :: 0x4c :: 0x24 :: 0x18 :: _ => some ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 24 }), 5⟩
  | 0x48 :: 0x0f :: 0x42 :: 0xc1 :: _ => some ⟨.cmov .b .q .rax (.reg .rcx), 4⟩
  | 0x48 :: 0x8b :: 0x74 :: 0x24 :: 0x08 :: _ => some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsp, disp := 8 }), 5⟩
  | 0x48 :: 0x03 :: 0x06 :: _ => some ⟨.bin .add .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
  | 0x72 :: 0x06 :: _ => some ⟨.jcc .b 6, 2⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0xff :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | 0x75 :: 0x10 :: _ => some ⟨.jcc .ne 16, 2⟩
  | 0x48 :: 0xc7 :: 0xc0 :: 0xfe :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.reg .rax) (.imm (-2)), 7⟩
  | 0x48 :: 0x8b :: 0x3c :: 0x24 :: _ => some ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp }), 4⟩
  | 0x48 :: 0x89 :: 0x87 :: 0x08 :: 0x09 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rdi, disp := 2312 }) (.reg .rax), 7⟩
  | 0x48 :: 0x8b :: 0x54 :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rsp, disp := 16 }), 5⟩
  | 0x48 :: 0x8b :: 0x02 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rdx }), 3⟩
  | 0x74 :: 0x2f :: _ => some ⟨.jcc .e 47, 2⟩
  | 0x77 :: 0x17 :: _ => some ⟨.jcc .a 23, 2⟩
  | 0x48 :: 0x89 :: 0x87 :: 0x28 :: 0x09 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rdi, disp := 2344 }) (.reg .rax), 7⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x38 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def memoryImage (base : Word) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base+BitVec.ofNat 64 i)))

def fetch (base : Word) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip-base).toNat))

def observe (i : Instr) (s : Cpu) : Event :=
  match i.op with
  | .call _ => (s.rip, none, some (s.regs.rsp-8, 8))
  | _ => Quic.PTOPeriodUncapped.X86_64.observe i s

inductive Fetched (base : Word) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {i : Instr} {tr : List Event} (alive : s.ms = none)
      (decoded : fetch base s = some i) (tail : Fetched base (step i s) tr t) :
      Fetched base s (observe i s :: tr) t

def ptoBase (base : Word) : Word := base-768

def continuation (base : Word) : Word := base+116

def offsets : List Nat :=
  [0, 4, 8, 13, 18, 25, 32, 42, 45, 47, 54, 56, 63, 66, 68, 71, 75, 78, 82, 85, 87, 92, 101, 106, 111, 116, 119, 121, 126, 129, 132, 134, 137, 139, 144, 147, 151, 156, 159, 161, 165, 167, 174, 176, 183, 187, 194, 199, 202, 205, 207, 217, 220, 222, 229, 234, 237, 239, 243, 245, 252, 254, 261, 268, 270, 274]

def frameBase (s : Cpu) : Word := s.regs.rsp-64

def localOffset : Word := 0x910
def peerOffset : Word := 0x7f8
def idleOffset : Word := 0x908
def pingOffset : Word := 0x928

def inputs (s : Cpu) : Inputs :=
  let conn := s.regs.rdi
  let word := s.mem.readSize .q
  ⟨word (conn+localOffset), word (conn+peerOffset), word s.regs.rsi, word s.regs.rdx,
    word (conn+smoothOffset), word (conn+varianceOffset), word (conn+delayOffset), word (conn+countOffset)⟩

structure Entry (base : Word) (s : Cpu) (readable writable executable : Word → Prop) : Prop where
  image : memoryImage base s.mem = byteImage
  ptoImage : Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) s.mem = Quic.PTOPeriodUncapped.X86_64.byteImage
  live : s.ms = none
  ip : s.rip = base
  stackLow : 64 ≤ s.regs.rsp.toNat
  stackHigh : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  connExtent : extent s.regs.rdi connectionSize
  clockExtent : extent s.regs.rsi 8
  keepExtent : extent s.regs.rdx 8
  stackCanonical : ∀ i, i < 72 → canonical (address (frameBase s) i) = true
  stackReadable : ∀ i, i < 72 → readable (address (frameBase s) i)
  stackWritable : ∀ i, i < 64 → writable (address (frameBase s) i)
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  clockCanonical : canonical s.regs.rsi = true
  keepCanonical : canonical s.regs.rdx = true
  clockReadable : ∀ i, i < 8 → readable (address s.regs.rsi i)
  keepReadable : ∀ i, i < 8 → readable (address s.regs.rdx i)
  connReadable : ∀ off ∈ [localOffset, peerOffset, smoothOffset, varianceOffset, delayOffset, countOffset],
    canonical (s.regs.rdi+off) = true ∧ ∀ i, i < 8 → readable (address (s.regs.rdi+off) i)
  connWritable : ∀ off ∈ [idleOffset, pingOffset],
    canonical (s.regs.rdi+off) = true ∧ ∀ i, i < 8 → writable (address (s.regs.rdi+off) i)
  ptoExtent : (ptoBase base).toNat + Quic.PTOPeriodUncapped.X86_64.byteImage.length ≤ 2^64
  ptoExecutable : ∀ i, i < Quic.PTOPeriodUncapped.X86_64.byteImage.length → executable (address (ptoBase base) i)
  ptoCanonical : ∀ i, i < Quic.PTOPeriodUncapped.X86_64.byteImage.length → canonical (address (ptoBase base) i) = true
  codeExtent : base.toNat + byteImage.length ≤ 2^64
  codeExecutable : ∀ i, i < byteImage.length → executable (address base i)
  codeCanonical : ∀ i, i < byteImage.length → canonical (address base i) = true
  connClock : apart s.regs.rdi connectionSize s.regs.rsi 8
  connKeep : apart s.regs.rdi connectionSize s.regs.rdx 8
  clockKeep : apart s.regs.rsi 8 s.regs.rdx 8
  connStack : apart s.regs.rdi connectionSize (frameBase s) 72
  clockStack : apart s.regs.rsi 8 (frameBase s) 72
  keepStack : apart s.regs.rdx 8 (frameBase s) 72
  codeConn : apart base byteImage.length s.regs.rdi connectionSize
  codeStack : apart base byteImage.length (frameBase s) 72
  ptoConn : apart (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length s.regs.rdi connectionSize
  ptoStack : apart (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length (frameBase s) 72

def savedWords (s : Cpu) : List (Word × Word) :=
  let f := frameBase s
  [(f+8, s.regs.rdi), (f+16, s.regs.rsi), (f+24, s.regs.rdx)]

def spilled (s : Cpu) : Mem :=
  (savedWords s).foldl (fun m (a,v) => m.writeSize .q a v) s.mem

def saveTrace (base : Word) (s : Cpu) : List Event :=
  let f := frameBase s
  [(address base 0, none, none), (address base 4, none, some (f+8, 8)),
   (address base 8, none, some (f+16, 8)), (address base 13, none, some (f+24, 8)),
   (address base 18, some (s.regs.rdi+localOffset, 8), none),
   (address base 25, some (s.regs.rdi+peerOffset, 8), none)]

def SaveExpected : Prop :=
  ∀ base s r w x, Entry base s r w x →
    ∃ t, Fetched base s (saveTrace base s) t ∧ t.rip = address base 32 ∧ t.ms = none ∧
      t.mem = spilled s ∧ t.regs.rsp = frameBase s+8 ∧
      t.regs.rcx = (inputs s).localUs ∧ t.regs.rax = (inputs s).peerMs ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = s.regs.rdx ∧
      Quic.PTOPeriodUncapped.X86_64.nonvolatile t = Quic.PTOPeriodUncapped.X86_64.nonvolatile s ∧
      Quic.PTOPeriodUncapped.X86_64.ambient t = Quic.PTOPeriodUncapped.X86_64.ambient s

def DecoderExpected : Prop :=
  (offsets.map fun i => ((decode (byteImage.drop i)).map (fun ins => i+ins.len)).getD 0) =
    offsets.drop 1 ++ [byteImage.length] ∧
  decode (byteImage.drop 111) = some ⟨.call (.rel (-884)), 5⟩

end Quic.IdleReset.X86_64
