import Proofs.QuicCheckEventX86_64Prepare

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false
open Quic.Vget.X86_64 (carry allOnes)
theorem jccTaken (s : Cpu) (live : s.ms = none) (c : Cc) (d : Val) (w : Nat)
    (yes : c.eval s.flags = true) (valid : canonical (s.rip + BitVec.ofNat 64 w + d) = true) :
    X86.step ⟨.jcc c d, w⟩ s = {s with rip := s.rip + BitVec.ofNat 64 w + d} := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, yes, valid]

theorem jccNotTaken (s : Cpu) (live : s.ms = none) (c : Cc) (d : Val) (w : Nat)
    (no : c.eval s.flags = false) :
    X86.step ⟨.jcc c d, w⟩ s = {s with rip := s.rip + BitVec.ofNat 64 w} := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, no]

end Quic.CheckEvent.X86_64
