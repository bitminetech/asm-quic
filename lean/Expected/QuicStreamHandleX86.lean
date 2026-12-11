import Expected.QuicStreamHandleImages
import Expected.QuicHandleX86

namespace Quic.StreamHandle.X86_64

open X86 Quic.Baseline

def wrapperRows : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x18], ⟨.bin .sub .q (.reg .rsp) (.imm 24),4⟩),
   ([0x48,0x29,0xfe], ⟨.bin .sub .q (.reg .rsi) (.reg .rdi),3⟩),
   ([0x48,0x89,0x34,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi),4⟩),
   ([0x48,0xc7,0x44,0x24,0x08,0x60,0x01,0x00,0x00],
      ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 352),9⟩),
   ([0x49,0x89,0xd0], ⟨.mov .q (.reg .r8) (.reg .rdx),3⟩),
   ([0x48,0x8d,0xb7,0xa0,0x03,0x00,0x00], ⟨.lea .q .rsi {base := some .rdi, disp := 928},7⟩),
   ([0x48,0x8d,0x54,0x24,0x08], ⟨.lea .q .rdx {base := some .rsp, disp := 8},5⟩),
   ([0x48,0x89,0xe1], ⟨.mov .q (.reg .rcx) (.reg .rsp),3⟩),
   ([0xe8,0xc5,0xfe,0xff,0xff], ⟨.call (.rel (-315)),5⟩),
   ([0x48,0x83,0xc4,0x18], ⟨.bin .add .q (.reg .rsp) (.imm 24),4⟩),
   ([0xc3], ⟨.ret,1⟩)]

def wrapperImage : List UInt8 := wrapperRows.flatMap Prod.fst

def code (base : Address) (m : Mem) : List UInt8 :=
  (List.range 48).map fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i))

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let remaining := (code base s.mem).drop (s.rip - base).toNat
  (wrapperRows.find? fun row => remaining.take row.1.length == row.1).map Prod.snd

def observe (s : Cpu) (i : Instr) : Quic.Handle.Registered.TraceEvent :=
  match i.op with
  | .call _ => (s.rip, none, some (s.regs.rsp - 8, 8))
  | _ => Quic.Handle.X86_64.observe s i

inductive Fetched (base : Address) : Cpu → List Quic.Handle.Registered.TraceEvent → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s u : Cpu} {i : Instr} {events : List Quic.Handle.Registered.TraceEvent}
      (running : s.ms = none) (instruction : fetch base s = some i)
      (remaining : Fetched base (step i s) events u) :
      Fetched base s (observe s i :: events) u

def frame (s : Cpu) : Address := s.regs.rsp - 24

def setupStores (s : Cpu) (base : Address) : List (Address × Address) :=
  [(frame s, s.regs.rsi - s.regs.rdi), (frame s + 8, 352), (s.regs.rsp - 32, base + 43)]

def savedMemory (s : Cpu) (base : Address) : Mem :=
  (setupStores s base).foldl (fun m (address, value) => m.writeSize .q address value) s.mem

def setupTrace (base : Address) (s : Cpu) : List Quic.Handle.Registered.TraceEvent :=
  [(base, none, none), (base + 4, none, none), (base + 7, none, some (frame s,8)),
   (base + 11, none, some (frame s + 8,8)), (base + 20, none, none), (base + 23, none, none),
   (base + 30, none, none), (base + 35, none, none), (base + 38, none, some (s.regs.rsp - 32,8))]

structure SetupEntry (base : Address) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  image : code base s.mem = wrapperImage
  stackCodeApart : ∀ i < 48, ∀ j < 32,
    base + BitVec.ofNat 64 i ≠ s.regs.rsp - 32 + BitVec.ofNat 64 j
  targetCanonical : canonical (base - 272) = true

def SetupExpected : Prop :=
  ∀ base s, SetupEntry base s → ∃ t,
    Fetched base s (setupTrace base s) t ∧
    t.ms = none ∧ t.regs.rsp = s.regs.rsp - 32 ∧ t.rip = base - 272 ∧ t.mem = savedMemory s base ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rdi + 928 ∧
    t.regs.rdx = frame s + 8 ∧ t.regs.rcx = frame s ∧ t.regs.r8 = s.regs.rdx ∧
    Quic.Handle.X86_64.nonvolatile t = Quic.Handle.X86_64.nonvolatile s ∧
    Quic.Handle.X86_64.ambient t = Quic.Handle.X86_64.ambient s

def finishTrace (base : Address) (s : Cpu) : List Quic.Handle.Registered.TraceEvent :=
  [(base + 43, none, none), (base + 47, some (s.regs.rsp + 24, 8), none)]

structure FinishEntry (base : Address) (s : Cpu) : Prop where
  pc : s.rip = base + 43
  running : s.ms = none
  image : code base s.mem = wrapperImage
  returnCanonical : canonical (s.mem.readSize .q (s.regs.rsp + 24)) = true

def FinishExpected : Prop :=
  ∀ base s, FinishEntry base s → ∃ t,
    Fetched base s (finishTrace base s) t ∧ t.ms = none ∧
    t.regs.rsp = s.regs.rsp + 32 ∧ t.rip = s.mem.readSize .q (s.regs.rsp + 24) ∧
    t.mem = s.mem ∧ t.regs.rax = s.regs.rax ∧
    Quic.Handle.X86_64.nonvolatile t = Quic.Handle.X86_64.nonvolatile s ∧
    Quic.Handle.X86_64.ambient t = Quic.Handle.X86_64.ambient s

end Quic.StreamHandle.X86_64
