import Proofs.QuicStreamTellARM64StreamPair
import Expected.QuicStreamTellARM64StreamImage
import Proofs.QuicStreamTellStreamSpan
import Proofs.QuicStreamTellARM64RoomAdmit
import Proofs.QuicStreamTellARM64Frame

namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os} {out : Address}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

variable {i : Fin 5} {inner : Load os.profile}

structure AtStream (a : Invocation os) (i : Fin 5) (s : Arm64.State) (out : Address) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.child .streamHandle
  base : StreamHandle.ARM64.argument s 0 = a.b.arena
  slot : StreamHandle.ARM64.argument s 1 = a.b.stream
  output : StreamHandle.ARM64.argument s 2 = out
  sp : s.sp = childSP os.profile a.b
  link : s.readReg64 (.gpr 30) = continuation (a.calls (streamSite os.profile i))
  dst : inside a.b.list out 8
  aligned : out.toNat % 8 = 0

theorem handleTarget (l : Load os.profile) : continuation l = (handleLoad l).actualCall + 4 :=
  by cases os <;> rfl

theorem AtStream.image (k : AtStream a i s out) (z : StreamImage a inner) :
    StreamHandle.ARM64.HasImage (a.b.child .streamHandle) s.mem ∧
    Handle.ARM64.HasImage inner.actualEntry s.mem := by
  apply z.image _ _ (MemoryFrame.perm k.frame)
  intro v hit
  have eq := k.frame.outside _ (z.fixed _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtStream.linked (k : AtStream a i s out) (e : Loaded l a) :
    StreamHandle.Linked.Mounted (handleOS os).profile (handleLoad (a.calls (streamSite os.profile i)))
      s.mem.read8 (fun v n => s.mem.canExec v n = true) := by
  have text := (k.frame.text e).linked
  have bind := e.located.streamMounted e.link e.incoming.1 e.geometry text
    (exec := fun v n => s.mem.canExec v n = true)
    (fun v n hit => (MemoryFrame.executable k.frame _ _).trans (e.executable v n hit)) i
  cases os <;> exact bind

theorem AtStream.input (k : AtStream a i s out) (g : Geometry os.profile a.b) {q : Request}
    (data : HandleData a.b (bytes s.mem) q) :
    StreamHandle.ARM64.outerInput s = ⟨word a.b.layout.table,352,word a.b.layout.stream,generation (bytes s.mem) a.b.stream⟩ := by
  have gen := Quic.HeapAlloc.ARM64.le32 s.mem a.b.stream (subvalid g.state g.generationInside.2)
  change HeapAlloc.readLE (bytes s.mem) a.b.stream.toNat 4 = _ at gen
  have table : (a.b.arena+928).toNat + 8 ≤ 2^64 := subvalid g.state (g.metadata (d := 928) (by decide))
  rw [StreamHandle.ARM64.outerInput,k.base,k.slot,read_word _ _ table,data.streamTable,
    generation,gen,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have off : a.b.stream - a.b.arena = word a.b.layout.stream := by
    rw [Buffers.stream,BitVec.add_comm,BitVec.add_sub_cancel]
  rw [off]

theorem AtStream.value (k : AtStream a i s out) (g : Geometry os.profile a.b) {q : Request}
    (data : HandleData a.b (bytes s.mem) q) : StreamHandle.ARM64.expectedResult s = q.stream := by
  rw [StreamHandle.ARM64.expectedResult,k.input g data]
  exact data.streamValue

end Quic.StreamTell.ARM64
