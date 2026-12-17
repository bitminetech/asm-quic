import Proofs.QuicStreamFreeARM64Push
import Proofs.QuicStreamFreeARM64ConnAtRun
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

variable {m : Bytes} {ret value : Address} {d : Nat}

structure Held (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : reg s 18 = reg a.initial 18 ∧ s.regs.read 31 = a.initial.regs.read 31
  state : reg s 27 = (buffers a).state
  stream : reg s 20 = ptr (buffers a) a.input.layout.stream

structure Resumed (a : Invocation os) (m : Bytes) (s : State) (ret value : Address) : Prop extends Held a m s where
  pc : s.pc = ret
  sp : s.sp = frameBase (buffers a)
  result : s.mem.read64 (outputCell (buffers a)) = value

theorem Control.held (c : Control a m s) : Held a m s :=
  ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.state,c.stream⟩

theorem Held.read (e : Loaded load a) (h : Held a m s) (fit : d + 8 ≤ (buffers a).extent) :
    s.mem.read64 (ptr (buffers a) d) = BitVec.ofNat 64 (readLE m d 8) :=
  (read_word _ _ (e.geometry.stateWord fit)).trans
    (h.view.read e.geometry fit)

theorem Held.resume (e : Loaded load a) (h : Held a m s)
    (stack : s.sp = frameBase (buffers a))
    (post : Looked a s t ret value) : Resumed a m t ret value := by
  obtain ⟨f,mem⟩ := post.frame e h.frame
  have out := outputCell_fit e
  have view := h.view.stack e.geometry out.read value
  have spill := outputCell_store e h.spill value
  rw [← mem] at view spill
  refine ⟨⟨f,view,spill,post.live,?_,?_,?_,⟨?_,?_⟩,?_,?_⟩,post.pc,post.sp.trans stack,?_⟩
  · exact (congrArg State.vregs post.ambient).trans h.vector
  · exact (congrArg State.tpidrEl0 post.ambient).trans h.thread
  · exact (congrArg State.fpsr post.ambient).trans h.fpsr
  · exact (post.kept 18 (by decide) (by decide) (by decide) (by decide)).trans h.reserved.1
  · exact (post.kept 31 (by decide) (by decide) (by decide) (by decide)).trans h.reserved.2
  · exact (post.kept 27 (by decide) (by decide) (by decide) (by decide)).trans h.state
  · exact (post.kept 20 (by decide) (by decide) (by decide) (by decide)).trans h.stream
  · rw [read_word _ _ out.fit,mem,wordWritten]

end Quic.StreamFree.ARM64
