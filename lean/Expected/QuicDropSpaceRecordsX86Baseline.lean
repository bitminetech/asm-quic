import Expected.QuicDropSpaceRecordsX86Plan
import Expected.QuicRingTidyX86Registered

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)

def stack (b : Buffers) : Region := ⟨b.sp-112,120⟩
def scratch (b : Buffers) : Region := ⟨b.sp-112,112⟩
def caller (b : Buffers) : Region := ⟨b.base,255⟩
def recordCode (b : Buffers) : Region := ⟨b.base-736,41⟩
def spaceCode (b : Buffers) : Region := ⟨b.base-2656,22⟩
def tidyCode (b : Buffers) : Region := ⟨b.base-80,66⟩

structure Code (b : Buffers) (m : Mem) : Prop where
  image : Image b.base m
  record : Quic.RecordAt.X86_64.memoryImage (b.base-736) m = Quic.RecordAt.X86_64.byteImage
  space : Quic.Space.X86_64.memoryImage (b.base-2656) m = Quic.Space.Registered.image .linuxX86
  tidy : Quic.RingTidy.X86_64.memoryImage (b.base-80) m = Quic.RingTidy.X86_64.byteImage

def Canon (r : Region) := ∀ j < r.size, canonical (addr r.base j) = true
def Outside (b : Buffers) := 255 ≤ (b.ret-b.base).toNat ∧ 41 ≤ (b.ret-(b.base-736)).toNat ∧
  22 ≤ (b.ret-(b.base-2656)).toNat ∧ 66 ≤ (b.ret-(b.base-80)).toNat

structure Call (os : OS) where
  a : Input
  s : Cpu
  loan : Loan
  l : Layout a.q a.r
  load : Load os.profile
  valid : Valid os.profile a l loan
  loaded : Loaded os.profile a.b load s.mem.read loan
  code : Code a.b s.mem
  data : Mirrors s.mem.read a.b.ram a.data
  request : Mirrors s.mem.read a.b.input a.raw
  state : s.regs.rdi = a.b.state
  source : s.regs.rsi = a.b.request
  link : s.mem.readSize .q a.b.sp = a.b.ret
  entry : s.rip = a.b.base
  running : s.ms = none
  sp : s.regs.rsp = a.b.sp
  aligned : a.b.sp.toNat % 16 = 8
  direction : s.flags.df = false
  away : Outside a.b
  resume : canonical a.b.ret = true
  ramCanon : Canon a.b.ram
  inputCanon : Canon a.b.input
  stackCanon : Canon (stack a.b)
  protectedText : ∀ r ∈ [caller a.b,recordCode a.b,spaceCode a.b,tidyCode a.b],
    r.Valid ∧ r.Disjoint a.b.ram ∧ r.Disjoint (stack a.b) ∧ Canon r ∧
      ∀ i < r.size, loan.executable (addr r.base i)

def ABI (s t : Cpu) : Prop :=
  t.ms = none ∧ t.regs.rsp = s.regs.rsp+8 ∧ ambient t = ambient s ∧ nonvolatile t = nonvolatile s

def Unchanged (b : Buffers) (m n : Mem) : Prop :=
  ∀ x, ¬ b.ram.Contains x → ¬ (scratch b).Contains x → n.read x = m.read x

def Children : OS → Prop
  | .linux => Quic.RecordAt.X86_64.LinuxExpected ∧ Quic.Space.X86_64.LinuxExpected ∧
      Quic.RingTidy.Registered.LinuxX86Expected
  | .windows => Quic.RecordAt.X86_64.WindowsExpected ∧ Quic.Space.X86_64.WindowsExpected ∧
      Quic.RingTidy.Registered.WindowsX86Expected
  | .macos => Quic.RecordAt.X86_64.MacosExpected ∧ Quic.Space.X86_64.MacosExpected ∧
      Quic.RingTidy.Registered.MacosX86Expected

def model (os : OS) : Registered.Model os.profile where
  callees := Children os
  Call := Call os
  State := Cpu
  Event := Access
  input := Call.a
  initial := Call.s
  step := fun c => advance c.a.b.base
  stop := fun c t => t.rip = c.a.b.ret
  execution := fun c t es => Route c.a.b.base c.s es t
  status := fun t => some t.regs.rax
  abi := fun c => ABI c.s
  frame := fun c t => Unchanged c.a.b c.s.mem t.mem
  bytes := fun c t => view t.mem.read c.a.b.ram
  plan := schedule.events

def LinuxExpected := Quic.Baseline.Equal (Registered.requirements (model .linux))
def WindowsExpected := Quic.Baseline.Equal (Registered.requirements (model .windows))
def MacosExpected := Quic.Baseline.Equal (Registered.requirements (model .macos))

end Quic.DropSpaceRecords.X86_64
