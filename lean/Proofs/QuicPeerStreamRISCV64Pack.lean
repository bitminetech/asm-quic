import Proofs.QuicPeerStreamRISCV64Invoke
import Proofs.QuicPeerStreamBorrow
import Expected.QuicStreamNewRISCV64Complete

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {i : Nat}

structure Supply (a : Invocation) (m : Bytes) (i : Nat) where
  ok : i < 2^60
  heap : a.input.layout.base.table < a.b.extent
  model : Bytes
  members : List Nat
  same : Agree a.b.extent (view m a.b.state) model
  directory : Directory a.input.layout a.b.extent model members

def createBuffers (a : Invocation) (s : RAMMachine) : StreamNew.Registered.Buffers :=
  ⟨a.calls.create.actualEntry,a.calls.inner.alloc.actualEntry,a.calls.inner.conn.actualEntry,
    a.calls.inner.index.actualEntry,reg s .x10,reg s .x11,reg s .x2,reg s .x1,a.b.extent⟩

theorem realize (e : Loaded load a) (c : Creating a m i s) :
    createBuffers a s = a.b.inner .linuxRV := by
  unfold createBuffers
  rw [← e.located.create,← e.located.alloc,← e.located.conn,← e.located.index]
  have r10 : s.regs.get? .x10 = some a.b.state := c.arg
  have r11 : s.regs.get? .x11 = some (a.b.localBase .linuxRV) := c.request
  have r2 : s.regs.get? .x2 = some (a.b.childSP .linuxRV) := c.sp
  simp only [reg,r10,r11,r2,c.link,Option.getD_some]
  rfl

def child (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i) :
    Quic.StreamNew.RISCV64.Invocation :=
  ⟨s,a.calls.create,a.calls.inner,a.b.extent,a.physical,a.footprint,
    adapt (realize e k) (k.prepared.resources e.geometry res.ok res.heap k.view res.same res.directory)⟩

theorem child_buffers (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i) :
    Quic.StreamNew.RISCV64.buffers (child e k res) = a.b.inner .linuxRV := realize e k

theorem child_layout (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i) :
    (child e k res).input.layout = a.input.layout :=
  adapt_layout (realize e k) (k.prepared.resources e.geometry res.ok res.heap k.view res.same res.directory)

theorem create_regs (e : Loaded load a) (k : Creating a m i s) :
    ∀ r ∈ [Register.x2,.x8,.x9,.x10,.x11,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
      (s.regs.get? r).isSome := by
  intro r hr
  simp at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact congrArg Option.isSome (show s.regs.get? .x2 = some _ from k.sp)
  · rw [← k.frame.1.regs .x8 (by simp [duringCall,volatileReg,ScratchRegister])]
    exact e.registers _ (by decide)
  · exact congrArg Option.isSome (show s.regs.get? .x9 = some _ from k.conn)
  · exact congrArg Option.isSome (show s.regs.get? .x10 = some _ from k.arg)
  · exact congrArg Option.isSome (show s.regs.get? .x11 = some _ from k.request)
  · exact congrArg Option.isSome (show s.regs.get? .x18 = some _ from k.bit)
  · exact congrArg Option.isSome (show s.regs.get? .x19 = some _ from k.limit)
  · exact congrArg Option.isSome (show s.regs.get? .x20 = some _ from k.current)
  · exact congrArg Option.isSome (show s.regs.get? .x21 = some _ from k.output)
  · exact congrArg Option.isSome (show s.regs.get? .x22 = some _ from k.state)
  · rw [← k.frame.1.regs .x23 (by simp [duringCall,volatileReg,ScratchRegister])]
    exact e.registers _ (by decide)
  · rw [← k.frame.1.regs .x24 (by simp [duringCall,volatileReg,ScratchRegister])]
    exact e.registers _ (by decide)
  · rw [← k.frame.1.regs .x25 (by simp [duringCall,volatileReg,ScratchRegister])]
    exact e.registers _ (by decide)
  · rw [← k.frame.1.regs .x26 (by simp [duringCall,volatileReg,ScratchRegister])]
    exact e.registers _ (by decide)
  · rw [← k.frame.1.regs .x27 (by simp [duringCall,volatileReg,ScratchRegister])]
    exact e.registers _ (by decide)

end Quic.PeerStream.RISCV64
