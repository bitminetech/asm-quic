import Proofs.QuicDetectLossX86Maximum
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

theorem addCarry (a b : Word) (f : Flags) :
    (Flags.add .q a b f).cf = decide ((a + b).toNat < b.toNat) := by
  simp [Flags.add, Flags.addCF, Value.uval, Size.bits, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  omega


structure Scaled (a : Invocation os) (s : Cpu) (off : Nat) : Prop extends ClockState a s off where
  amount : s.regs.r13 = (scaledW a.input.x)

structure DelayReady (a : Invocation os) (s : Cpu) (off : Nat) : Prop extends ClockState a s off where
  delay : s.regs.r13 = (delayW a.input.x)

end Quic.DetectLoss.Machine.X86_64
