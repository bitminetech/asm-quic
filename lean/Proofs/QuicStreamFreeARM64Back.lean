import Proofs.QuicStreamFreeARM64Execute
import Proofs.QuicStreamFreeARM64Test
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {rx : Bool}

theorem Control.jump (c : Control a m s) (v : Address) :
    Control a m {s with pc := v} :=
  ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩

theorem empty_loop (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = position (buffers a) (.loop rx))
    (empty : readLE m (headPos a.input.layout rx) 8 = 0) :
    ∃ t, Runs a (trace (publicKey a.input) (.empty rx)) s t ∧ Control a m t ∧
      t.pc = position (buffers a) (afterLoop rx) := by
  cases rx
  · obtain ⟨t,run,next,_,dest⟩ := send_test e c pc (q := 0) (by
      change readLE m (a.input.layout.stream + 72) 8 = 0 at empty
      rw [empty]; rfl)
    exact ⟨t,run,next,dest⟩
  · obtain ⟨t,run,next,_,dest⟩ := receive_test e c pc (q := 0) (by
      change readLE m (a.input.layout.stream + 304) 8 = 0 at empty
      rw [empty]; rfl)
    exact ⟨t,run,next,dest⟩

theorem repeat_loop (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (heapArgs (buffers a) rx).continuation) :
    ∃ t, Runs a (if rx then receiveBack (buffers a) else sendBack (buffers a)) s t ∧
      Control a m t ∧ t.pc = position (buffers a) (.loop rx) := by
  cases rx
  · have ready : At a s 104 := c.atPC pc
    have dest : (op17fffff7 s).pc = (buffers a).entry + 68 := by
      unfold op17fffff7
      dsimp only
      rw [ready.pc]
      bv_omega
    exact ⟨op17fffff7 s,site26 e ready,c.jump (op17fffff7 s).pc,dest⟩
  · have ready : At a s 144 := c.atPC pc
    have dest : (op17fffff7 s).pc = (buffers a).entry + 108 := by
      unfold op17fffff7
      dsimp only
      rw [ready.pc]
      bv_omega
    exact ⟨op17fffff7 s,site36 e ready,c.jump (op17fffff7 s).pc,dest⟩

end Quic.StreamFree.ARM64
