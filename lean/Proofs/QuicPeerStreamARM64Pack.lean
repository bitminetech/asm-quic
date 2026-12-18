import Proofs.QuicPeerStreamARM64Invoke
import Proofs.QuicPeerStreamBorrow
import Expected.QuicStreamNewARM64Complete

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {i : Nat}

structure Supply (a : Invocation os) (m : Bytes) (i : Nat) where
  ok : i < 2^60
  heap : a.input.layout.base.table < a.b.extent
  model : Bytes
  members : List Nat
  same : Agree a.b.extent (view m a.b.state) model
  directory : Directory a.input.layout a.b.extent model members

def createBuffers (a : Invocation os) (s : State) : StreamNew.Registered.Buffers :=
  ⟨a.calls.create.actualEntry,a.calls.inner.alloc.actualEntry,a.calls.inner.conn.actualEntry,
    a.calls.inner.index.actualEntry,reg s 0,reg s 1,s.sp,reg s 30,a.b.extent⟩

theorem realize (e : Loaded load a) (c : Creating a m i s) :
    createBuffers a s = a.b.inner os.profile := by
  unfold createBuffers
  rw [← e.located.create,← e.located.alloc,← e.located.conn,← e.located.index]
  rw [c.arg,c.request,c.sp,c.link]
  rfl

def child (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i) :
    Quic.StreamNew.ARM64.Invocation os :=
  ⟨s,a.calls.create,a.calls.inner,a.b.extent,
    adapt (realize e k) (k.prepared.resources e.geometry res.ok res.heap k.view res.same res.directory)⟩

theorem child_buffers (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i) :
    Quic.StreamNew.ARM64.buffers (child e k res) = a.b.inner os.profile := realize e k

theorem child_layout (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i) :
    (child e k res).input.layout = a.input.layout :=
  adapt_layout (realize e k) (k.prepared.resources e.geometry res.ok res.heap k.view res.same res.directory)

end Quic.PeerStream.ARM64
