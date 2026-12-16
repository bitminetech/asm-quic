import Proofs.QuicStreamAckedARM64MoveProof
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

structure Moved (a : Invocation os) (b : Bool) (s : State) (r : Interval) : Prop
    extends Working a s r where
  pc : Located a s (resumeOffset (moveSite b))

theorem Moving.back (h : Moving a b s r) (e : Loaded l a) {es : List Event}
    {i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a eng b s)}
    (done : StreamAdvance.ARM64.Completed (d.load (moveSite b)) (mover a eng b s i) es t)
    (w : MemoryFrame (borrowed os.profile (buffers a)) s.mem t.mem) :
    Moved a b t r := by
  have link := continuation_eq (bound_calls e d) (moveSite b)
  have saved := h.saved.borrow e.geometry w
  have writes := h.writes.trans (w.weaken (borrowed_in _ _))
  have ab := done.abi
  have fixed : Fixed a t := by
    refine ⟨ab.2.2.2.1.trans h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    exact (ab.2.2.2.2.1 j hi).trans (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30)
  have kept (j : BitVec 5) (hi : 18 ≤ j.toNat) (gpr : j ≠ 31#5) : reg t j = reg s j := by
    simp only [reg,State.readReg64,beq_iff_eq,gpr,if_false]
    exact ab.2.2.2.2.1 j hi
  exact ⟨⟨⟨ab.2.2.1,ab.2.1.trans h.sp,fixed,saved,writes⟩,
    (kept 19 (by decide) (by decide)).trans h.state,
    (kept 20 (by decide) (by decide)).trans h.ptr,
    (kept 21 (by decide) (by decide)).trans h.start,
    (kept 22 (by decide) (by decide)).trans h.stop⟩,ab.1.trans link⟩

end Quic.StreamAcked.ARM64
