import Proofs.QuicDiscardSpaceX86TimerEffect
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {u : TimerPlacement d}

open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a s} {e : Loaded l a} {m : Bytes} {es : List TimerEvent}

theorem TimerResult.frame (r : TimerResult h e u m es t) :
    MemoryFrame (childWrite os.profile (buffers a)) s.mem t.mem := by
  intro v free
  apply r.output.2.1
  · change PTOPeriod.apart v 1 (s.regs.rsp - 64) 64
    rw [h.sp_eq]
    intro k hk j hj bad
    have zero : k = 0 := by omega
    rw [zero,show v + BitVec.ofNat 64 0 = v from BitVec.add_zero v] at bad
    exact free (.inr (bad.symm ▸ timer_stack_address e hj))
  · change PTOPeriod.apart v 1 (s.regs.rdi + lossTimerOffset) 8
    rw [h.conn]
    intro k hk j hj bad
    have zero : k = 0 := by omega
    rw [zero,show v + BitVec.ofNat 64 0 = v from BitVec.add_zero v] at bad
    have f := a.input.connField 2304 (by decide) (by decide)
    exact free (.inl (bad.symm ▸ offset_in e.geometry.stateValid (f.area e.geometry) hj))

theorem TimerResult.fixed (r : TimerResult h e u m es t) : Fixed a t := by
  have same : PTOPeriod.X86_64.ambient t = PTOPeriod.X86_64.ambient s := r.abi.2.2.2.2.2.2.2
  simp only [PTOPeriod.X86_64.ambient,Prod.mk.injEq] at same
  refine Eq.trans ?_ h.fixed
  simp only [HeapFree.X86_64.ambient,Prod.mk.injEq]
  exact ⟨same.2.2.2.2.2,same.1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2.1⟩

theorem TimerResult.control (r : TimerResult h e u m es t)
    : Control a t := by
  have wr := r.frame

  have sp : t.regs.rsp = Quic.DiscardSpace.Machine.X86_64.frame (buffers a) := by
    change t.regs.rsp = _
    rw [r.abi.2.1]
    change s.regs.rsp + 8 = _
    rw [h.sp]
    bv_omega
  exact ⟨r.abi.1,sp,r.fixed,h.saved.child e.geometry wr,
    h.writes.trans (wr.weaken fun _ => child_mutable)⟩

end Quic.DiscardSpace.Machine.X86_64
