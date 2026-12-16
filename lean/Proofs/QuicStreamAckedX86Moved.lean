import Proofs.QuicStreamAckedX86MoveProof
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

structure Moved (a : Invocation os) (b : Bool) (s : Cpu) (r : Interval) : Prop
    extends Working a s r where
  pc : Located a s (resumeOffset (moveSite b))
  zero : s.regs.rax = 0

theorem Moving.back (h : Moving a b s r) (e : Loaded l a) {es : List Event}
    {i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a eng b s)}
    (done : StreamAdvance.X86_64.Completed (d.load (moveSite b)) (mover a eng b s i) es t)
    (w : MemoryFrame (borrowed os.profile (buffers a)) s.mem t.mem) :
    Moved a b t r := by
  have link := continuation_eq (bound_calls e d) (moveSite b)
  have saved := h.saved.borrow e.geometry w
  have writes := h.writes.trans (w.weaken (borrowed_in _ _))
  have ab := done.abi
  have keep := ab.2.2.2.1
  have sp : t.regs.rsp = frame (buffers a) := by
    have eq : t.regs.rsp = s.regs.rsp + 8 := ab.2.1
    rw [eq,h.sp]; bv_omega
  have fixed : Fixed a t :=
    ⟨ab.2.2.2.2.trans h.fixed.1,(keep .r14 (by simp [Quic.HeapFree.X86_64.preserved])).trans h.fixed.2.1,
      (keep .r15 (by simp [Quic.HeapFree.X86_64.preserved])).trans h.fixed.2.2⟩
  exact ⟨⟨⟨ab.2.2.1,sp,fixed,saved,writes⟩,
    (keep .rbp (by simp [Quic.HeapFree.X86_64.preserved])).trans h.ptr,
    (keep .r12 (by simp [Quic.HeapFree.X86_64.preserved])).trans h.start,
    (keep .r13 (by simp [Quic.HeapFree.X86_64.preserved])).trans h.stop,
    (keep .rbx (by simp [Quic.HeapFree.X86_64.preserved])).trans h.list⟩,
    ab.1.trans link,done.ret⟩

end Quic.StreamAcked.X86_64
