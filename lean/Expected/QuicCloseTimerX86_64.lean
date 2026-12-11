import Expected.QuicCloseTimerLinked
import Expected.QuicPTOPeriodX86_64Equal
import Expected.QuicPTOPeriodUncappedX86_64Equal
import Expected.QuicCloseTimerArithmetic

namespace Quic.CloseTimer.X86_64
open X86
open Quic.PTOPeriodUncapped (apart extent connectionSize delayOffset smoothOffset varianceOffset countOffset Event)
open Quic.PTOPeriodUncapped.X86_64 (address)

def byteImage : List UInt8 :=
  [0x48, 0x83, 0xec, 0x28, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x74, 0x24, 0x08,
   0x48, 0xc7, 0x44, 0x24, 0x10, 0x02, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x87, 0xf8,
   0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x74, 0x24, 0x10, 0x48,
   0x8d, 0x54, 0x24, 0x18, 0xe8, 0xa0, 0xfe, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x75,
   0x22, 0x48, 0x8b, 0x44, 0x24, 0x18, 0x48, 0x8b, 0x4c, 0x24, 0x08, 0x4c, 0x8b,
   0x01, 0x49, 0x01, 0xc0, 0x72, 0x10, 0x49, 0x01, 0xc0, 0x72, 0x0b, 0x49, 0x01,
   0xc0, 0x72, 0x06, 0x49, 0x83, 0xf8, 0xff, 0x75, 0x07, 0x49, 0xc7, 0xc0, 0xfe,
   0xff, 0xff, 0xff, 0x48, 0x8b, 0x3c, 0x24, 0x4c, 0x89, 0x87, 0x20, 0x09, 0x00,
   0x00, 0x48, 0xc7, 0x87, 0x00, 0x09, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x48,
   0xc7, 0x87, 0x28, 0x09, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x31, 0xc0, 0x48,
   0x83, 0xc4, 0x28, 0xc3]

/-- Decode the reached encodings of the checked close timer image. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: 0x28 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 0x48 :: 0x89 :: 0x3c :: 0x24 :: _ => some ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdi), 4⟩
  | 0x48 :: 0x89 :: 0x74 :: 0x24 :: 0x08 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 8 }) (.reg .rsi), 5⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x10 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 16 }) (.imm 2), 9⟩
  | 0x48 :: 0xc7 :: 0x87 :: 0xf8 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rdi, disp := 2296 }) (.imm 0), 11⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x10 :: _ => some ⟨.lea .q .rsi { base := some .rsp, disp := 16 }, 5⟩
  | 0x48 :: 0x8d :: 0x54 :: 0x24 :: 0x18 :: _ => some ⟨.lea .q .rdx { base := some .rsp, disp := 24 }, 5⟩
  | 0xe8 :: 0xa0 :: 0xfe :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-0x160)), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x75 :: 0x22 :: _ => some ⟨.jcc .ne 34, 2⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 24 }), 5⟩
  | 0x48 :: 0x8b :: 0x4c :: 0x24 :: 0x08 :: _ => some ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 8 }), 5⟩
  | 0x4c :: 0x8b :: 0x01 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rcx }), 3⟩
  | 0x49 :: 0x01 :: 0xc0 :: _ => some ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩
  | 0x72 :: 0x10 :: _ => some ⟨.jcc .b 16, 2⟩
  | 0x72 :: 0x0b :: _ => some ⟨.jcc .b 11, 2⟩
  | 0x72 :: 0x06 :: _ => some ⟨.jcc .b 6, 2⟩
  | 0x49 :: 0x83 :: 0xf8 :: 0xff :: _ => some ⟨.bin .cmp .q (.reg .r8) (.imm (-1)), 4⟩
  | 0x75 :: 0x07 :: _ => some ⟨.jcc .ne 7, 2⟩
  | 0x49 :: 0xc7 :: 0xc0 :: 0xfe :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.reg .r8) (.imm (-2)), 7⟩
  | 0x48 :: 0x8b :: 0x3c :: 0x24 :: _ => some ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp }), 4⟩
  | 0x4c :: 0x89 :: 0x87 :: 0x20 :: 0x09 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rdi, disp := 2336 }) (.reg .r8), 7⟩
  | 0x48 :: 0xc7 :: 0x87 :: 0x00 :: 0x09 :: 0x00 :: 0x00 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.mem { base := some .rdi, disp := 2304 }) (.imm (-1)), 11⟩
  | 0x48 :: 0xc7 :: 0x87 :: 0x28 :: 0x09 :: 0x00 :: 0x00 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.mem { base := some .rdi, disp := 2344 }) (.imm (-1)), 11⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x28 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def memoryImage (base : Word) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (address base i)))

def fetch (base : Word) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

def observe (i : Instr) (s : Cpu) : Event :=
  match i.op with
  | .call _ => (s.rip, none, some (s.regs.rsp - 8, 8))
  | _ => Quic.PTOPeriodUncapped.X86_64.observe i s

inductive Fetched (base : Word) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {i : Instr} {tr : List Event} (alive : s.ms = none)
      (decoded : fetch base s = some i) (tail : Fetched base (step i s) tr t) :
      Fetched base s (observe i s :: tr) t

def stackBase (s : Cpu) : Word := s.regs.rsp - 48

def ptoBase (base : Word) : Word := base - 0x130

def continuation (base : Word) : Word := address base 48

def closeOffset : Word := 0x920
def lossOffset : Word := 0x900
def pingOffset : Word := 0x928

structure Entry (base : Word) (s : Cpu) (readable writable executable : Word → Prop) : Prop where
  image : memoryImage base s.mem = byteImage
  ptoImage : Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) s.mem = Quic.PTOPeriodUncapped.X86_64.byteImage
  live : s.ms = none
  ip : s.rip = base
  stackLow : 48 ≤ s.regs.rsp.toNat
  stackHigh : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  connExtent : extent s.regs.rdi connectionSize
  clockExtent : extent s.regs.rsi 8
  stackCanonical : ∀ i, i < 56 → canonical (address (stackBase s) i) = true
  stackReadable : ∀ i, i < 56 → readable (address (stackBase s) i)
  stackWritable : ∀ i, i < 48 → writable (address (stackBase s) i)
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  clockCanonical : canonical s.regs.rsi = true
  clockReadable : ∀ i, i < 8 → readable (address s.regs.rsi i)
  connReadable : ∀ off ∈ [smoothOffset, varianceOffset, delayOffset, countOffset],
    canonical (s.regs.rdi + off) = true ∧ ∀ i, i < 8 → readable (address (s.regs.rdi + off) i)
  connWritable : ∀ off ∈ [countOffset, closeOffset, lossOffset, pingOffset],
    canonical (s.regs.rdi + off) = true ∧ ∀ i, i < 8 → writable (address (s.regs.rdi + off) i)
  ptoExtent : (ptoBase base).toNat + Quic.PTOPeriodUncapped.X86_64.byteImage.length ≤ 2^64
  ptoExecutable : ∀ i, i < Quic.PTOPeriodUncapped.X86_64.byteImage.length → executable (address (ptoBase base) i)
  ptoCanonical : ∀ i, i < Quic.PTOPeriodUncapped.X86_64.byteImage.length → canonical (address (ptoBase base) i) = true
  codeExtent : base.toNat + byteImage.length ≤ 2^64
  codeExecutable : ∀ i, i < byteImage.length → executable (address base i)
  codeCanonical : ∀ i, i < byteImage.length → canonical (address base i) = true
  connClock : apart s.regs.rdi connectionSize s.regs.rsi 8
  connStack : apart s.regs.rdi connectionSize (stackBase s) 56
  clockStack : apart s.regs.rsi 8 (stackBase s) 56
  codeConn : apart base byteImage.length s.regs.rdi connectionSize
  codeStack : apart base byteImage.length (stackBase s) 56
  ptoConn : apart (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length s.regs.rdi connectionSize
  ptoStack : apart (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length (stackBase s) 56

def prefixStores (base : Word) (s : Cpu) : List (Word × Word) :=
  let f := stackBase s
  [(f + 8, s.regs.rdi), (f + 16, s.regs.rsi), (f + 24, 2),
   (s.regs.rdi + countOffset, 0), (f, continuation base)]

def preparedMemory (base : Word) (s : Cpu) : Mem :=
  (prefixStores base s).foldl (fun m (a,v) => m.writeSize .q a v) s.mem

def ptoInputs (s : Cpu) : Quic.PTOPeriodUncapped.PublicWords :=
  ⟨2, s.mem.readSize .q (s.regs.rdi + smoothOffset),
    s.mem.readSize .q (s.regs.rdi + varianceOffset),
    s.mem.readSize .q (s.regs.rdi + delayOffset), 0⟩

def prefixTrace (base : Word) (s : Cpu) : List Event :=
  let f := stackBase s
  [(address base 0, none, none), (address base 4, none, some (f + 8, 8)),
   (address base 8, none, some (f + 16, 8)), (address base 13, none, some (f + 24, 8)),
   (address base 22, none, some (s.regs.rdi + countOffset, 8)),
   (address base 33, none, none), (address base 38, none, none),
   (address base 43, none, some (f, 8))]

def PrefixExpected : Prop :=
  ∀ base s r w x, Entry base s r w x →
    ∃ t, Fetched base s (prefixTrace base s) t ∧ t.mem = preparedMemory base s ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rdx = stackBase s + 32 ∧ t.regs.rsp = stackBase s ∧
      Quic.PTOPeriodUncapped.X86_64.Entry (ptoBase base) t r w x ∧
      Quic.PTOPeriodUncapped.X86_64.PeriodIO t r ∧
      Quic.PTOPeriodUncapped.X86_64.inputs t = ptoInputs s ∧
      t.mem.readSize .q t.regs.rsp = continuation base ∧
      Quic.PTOPeriodUncapped.X86_64.nonvolatile t = Quic.PTOPeriodUncapped.X86_64.nonvolatile s ∧
      Quic.PTOPeriodUncapped.X86_64.ambient t = Quic.PTOPeriodUncapped.X86_64.ambient s

end Quic.CloseTimer.X86_64
