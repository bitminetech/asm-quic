import Proofs.QuicStreamFreeX86Borrow
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {v : Address}

open Quic.HeapAlloc.Registered (offset_in)

theorem lookup_read (e : Loaded load a)
    (t : Borrow os.profile (buffers a) (inputCell (buffers a)) (outputCell (buffers a)) v) :
    ∀ i < 8, a.readable (v + BitVec.ofNat 64 i) := by
  intro i hi
  apply (e.readable _ _).1
  exact t.read.imp (fun yes => offset_in e.geometry.stateValid yes hi)
    (fun yes => .inr (offset_in e.geometry.stackValid yes hi))

theorem lookup_separate (p : Buffers) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    p.sp - 128 + BitVec.ofNat 64 i ≠ outputCell p + BitVec.ofNat 64 j := by
  unfold outputCell frameBase
  bv_omega

theorem lookup_rsp (p : Buffers) : p.sp - 128 + 8 = frameBase p := by
  unfold frameBase
  bv_omega

end Quic.StreamFree.X86_64
