import Expected.QuicSetLossTimerRFCX86_64PeriodCall

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (apart connectionSize extent smoothOffset varianceOffset delayOffset countOffset Event)
open Quic.PTOPeriod.X86_64 (address)

def periodFrame (s : Cpu) : Val := s.regs.rsp - 8

def periodWords (s : Cpu) (anti : Bool) : Quic.PTOPeriodUncapped.PublicWords :=
  ⟨callIndex anti s, s.mem.readSize .q (s.regs.rbx + smoothOffset),
    s.mem.readSize .q (s.regs.rbx + varianceOffset), s.mem.readSize .q (s.regs.rbx + delayOffset),
    s.mem.readSize .q (s.regs.rbx + countOffset)⟩

def preparePeriod (base : Val) (anti : Bool) (s : Cpu) : Mem :=
  (s.mem.writeSize .q s.regs.rsp (callIndex anti s)).writeSize .q
    (periodFrame s) (periodContinuation base anti)

structure PeriodEntry (base : Val) (anti : Bool) (s : Cpu)
    (r w x : Val → Prop) : Prop where
  live : s.ms = none
  pc : s.rip = periodAt base anti 0
  timerImage : memoryImage base s.mem = image
  periodImage : Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) s.mem = Quic.PTOPeriodUncapped.X86_64.byteImage
  timerFrame : apart base image.length (periodFrame s) 24
  periodFrameSeparate : apart (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length (periodFrame s) 24
  connFrame : apart s.regs.rbx connectionSize (periodFrame s) 24
  target : canonical (ptoBase base) = true
  continuation : canonical (periodContinuation base anti) = true
  codeExtent : (ptoBase base).toNat + Quic.PTOPeriodUncapped.X86_64.byteImage.length ≤ 2^64
  codeExecutable : ∀ i, i < Quic.PTOPeriodUncapped.X86_64.byteImage.length → x (address (ptoBase base) i)
  canonicalCode : ∀ i, i < Quic.PTOPeriodUncapped.X86_64.byteImage.length → canonical (address (ptoBase base) i) = true
  stackExtent : (periodFrame s).toNat + 8 ≤ 2^64
  stackAligned : (periodFrame s).toNat % 16 = 8
  inputCanonical : canonical s.regs.rsp = true
  outputCanonical : canonical (s.regs.rsp + 8) = true
  connExtent : extent s.regs.rbx connectionSize
  inputExtent : extent s.regs.rsp 8
  outputExtent : extent (s.regs.rsp + 8) 8
  directionClear : s.flags.df = false
  inputReadable : ∀ i, i < 8 → r (address s.regs.rsp i)
  stackReadable : ∀ i, i < 8 → r (address (periodFrame s) i)
  outputWritable : ∀ i, i < 8 → w (address (s.regs.rsp + 8) i)
  connReadable : ∀ off ∈ [smoothOffset, varianceOffset, delayOffset, countOffset],
    canonical (s.regs.rbx + off) = true ∧ ∀ i, i < 8 → r (s.regs.rbx + off + BitVec.ofNat 64 i)

def PeriodReturnExpected : Prop :=
  ∀ base anti s r w x, PeriodEntry base anti s r w x →
    let result := Quic.PTOPeriodUncapped.result (periodWords s anti)
    ∃ (callTrace leafTrace : List Event) (u t : Cpu),
      Fetched base s callTrace u ∧
      Quic.PTOPeriodUncapped.X86_64.FetchedFull (ptoBase base) u leafTrace t ∧
      callTrace.length = 6 ∧ leafTrace.length ≤ 30 ∧
      t.rip = periodContinuation base anti ∧ t.regs.rsp = s.regs.rsp ∧ t.ms = none ∧
      t.regs.rax = result.1 ∧
      Quic.PTOPeriod.X86_64.nonvolatile t = Quic.PTOPeriod.X86_64.nonvolatile s ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s ∧
      t.mem = match result.2 with
        | some v => (preparePeriod base anti s).writeSize .q (s.regs.rsp + 8) v
        | none => preparePeriod base anti s

end Quic.SetLossTimer.RFC9002.X86_64
