import Proofs.QuicOnStreamResetX86_64Send


namespace Quic.OnStreamReset.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
set_option linter.unusedSimpArgs false
variable (c)


open Quic.StreamResetLocal.Registered (arena streamOf errorOf)

theorem privateBytes (f : Private c s) (v : Address) (avoid : ¬ c.d.frame.Contains v) :
    StreamResetLocal.X86_64.bytes s.mem v.toNat = StreamResetLocal.X86_64.bytes c.s.mem v.toNat := by
  change HeapFree.X86_64.bytes _ _ = HeapFree.X86_64.bytes _ _
  exact (StreamDropRx.X86_64.bytes_address s.mem v).trans
    ((congrArg UInt8.ofBitVec (f v avoid)).trans (StreamDropRx.X86_64.bytes_address c.s.mem v).symm)

theorem visit (h : Back c t es) (yes : c.d.d.v.answer ≠ 0)
    (arrived : Arrival c.d (send c t)) : ∃ ys u, Visit (station os) c.resources (send c t) ys u := by
  have mem : Private c (send c t) := privateSend c h
  have eq := privateBytes c mem
  apply dispatch (station os) (by cases os <;> rfl) c.resources c.loans arrived yes
    (c.loans.arenaMatch eq) _ (c.loans.errorMatch eq)
  have off : streamOf (StreamResetLocal.X86_64.bytes (send c t).mem) c.d.buffers =
      ((send c t).mem.readSize .q c.d.d.b.output).toNat :=
    Quic.HeapFree.X86_64.le64 _ _ c.loans.geometry.offsetValid
  rw [off,outputEq]
  have saved := savedAgain c t (i := 0) (by decide)
  simp [atByte] at saved
  rw [saved,resultWord c h]

theorem staleResult (h : Back c t es) (no : c.d.d.v.answer = 0) :
    Exact c.resources (StreamResetLocal.X86_64.bytes t.mem) :=
  stale c.resources no (c.loans.arenaMatch (privateBytes c (after c h)))

end Quic.OnStreamReset.X86_64
