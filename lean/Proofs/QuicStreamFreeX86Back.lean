import Proofs.QuicStreamFreeX86Execute
import Proofs.QuicStreamFreeX86Test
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

variable {m : Bytes} {rx : Bool}

theorem Control.jump (c : Control a m s) (v : Address) :
    Control a m {s with rip := v} :=
  ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩

theorem empty_loop (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = position (buffers a) (.loop rx))
    (empty : readLE m (headPos a.input.layout rx) 8 = 0) :
    ∃ t, Runs a (trace (publicKey a.input) (.empty rx)) s t ∧ Control a m t ∧
      t.rip = position (buffers a) (afterLoop rx) := by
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
    (pc : s.rip = (heapArgs (buffers a) rx).continuation) :
    ∃ t, Runs a (if rx then receiveBack (buffers a) else sendBack (buffers a)) s t ∧
      Control a m t ∧ t.rip = position (buffers a) (.loop rx) := by
  cases rx
  · have ready : At a s 95 := c.atPC pc
    have dest : (opebdb s).rip = (buffers a).entry + 60 := by
      unfold opebdb
      dsimp only
      rw [ready.pc]
      bv_omega
    have step := site27 e ready (by
      change canonical (opebdb s).rip = true
      rw [dest]
      exact code_canonical e 60 (by decide))
    refine ⟨opebdb s,?_,c.jump (opebdb s).rip,dest⟩
    change Runs a [⟨s.rip,2,[]⟩] s (opebdb s) at step
    rw [ready.pc] at step
    exact step
  · have ready : At a s 138 := c.atPC pc
    have dest : (opebd5 s).rip = (buffers a).entry + 97 := by
      unfold opebd5
      dsimp only
      rw [ready.pc]
      bv_omega
    have step := site37 e ready (by
      change canonical (opebd5 s).rip = true
      rw [dest]
      exact code_canonical e 97 (by decide))
    refine ⟨opebd5 s,?_,c.jump (opebd5 s).rip,dest⟩
    change Runs a [⟨s.rip,2,[]⟩] s (opebd5 s) at step
    rw [ready.pc] at step
    exact step

end Quic.StreamFree.X86_64
