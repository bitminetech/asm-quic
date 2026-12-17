import Proofs.QuicStreamNewRISCV64Return
import Proofs.QuicStreamNewProgress

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {ret value : Address} {d : Nat}

structure Held (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  state : HasWord s 25 (buffers a).state
  conn : HasWord s 9 (ptr (buffers a) a.input.layout.base.conn)

structure Resumed (a : Invocation) (m : Bytes) (s : RAMMachine) (ret value : Address) : Prop extends Held a m s where
  pc : s.regs.get? .PC = some ret
  sp : HasWord s 2 (frameBase (buffers a))
  result : mappedBytes (mapping a s) (outputCell (buffers a)) 8 = value

theorem Control.held (c : Control a m s)
    (conn : HasWord s 9 (ptr (buffers a) a.input.layout.base.conn)) : Held a m s :=
  ⟨c.frame,c.view,c.spill,c.state,conn⟩

theorem Held.read (e : Loaded load a) (h : Held a m s) (fit : d + 8 ≤ (buffers a).extent) :
    mappedBytes (mapping a s) (ptr (buffers a) d) 8 = BitVec.ofNat 64 (readLE m d 8) :=
  (mappedWord (e.geometry.stateWord fit) (show bytes a s = bytes a s from rfl)).trans
    (h.view.read e.geometry fit)

theorem Held.resume (e : Loaded load a) (h : Held a m s)
    (stack : HasWord s 2 (frameBase (buffers a)))
    (post : Looked a s t ret value) : Resumed a m t ret value := by
  obtain ⟨f,mem⟩ := post.frame e h.frame
  have out := outputCell_fit e
  have view := h.view.stack e.geometry out.read value
  have spill := outputCell_store e h.spill value
  rw [← mem] at view spill
  refine ⟨⟨f,view,spill,?_,?_⟩,post.pc,?_,?_⟩
  · exact (post.kept .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.state
  · exact (post.kept .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.conn
  · exact (post.kept .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stack
  · rw [mappedWord out.fit (show bytes a t = bytes a t from rfl),mem,wordWritten]

end Quic.StreamNew.RISCV64
