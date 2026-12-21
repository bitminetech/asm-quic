import Proofs.QuicStreamTellX86StreamPair
import Expected.QuicStreamTellX86StreamImage
import Proofs.QuicStreamTellStreamSpan
import Proofs.QuicStreamTellX86RoomAdmit
import Proofs.QuicStreamTellX86Frame

namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os} {out : Address}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.X86_64 (bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

variable {i : Fin 5} {inner : Load os.profile}

structure AtStream (a : Invocation os) (i : Fin 5) (s : Cpu) (out : Address) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.child .streamHandle
  base : s.regs.rdi = a.b.arena
  slot : s.regs.rsi = a.b.stream
  output : s.regs.rdx = out
  sp : s.regs.rsp = childSP os.profile a.b
  link : s.mem.readSize .q s.regs.rsp = continuation (a.calls (streamSite os.profile i))
  df : s.flags.df = false
  dst : inside a.b.list out 8
  aligned : out.toNat % 8 = 0

theorem handleTarget (l : Load os.profile) : continuation l = (handleLoad l).actualCall + 5 :=
  by cases os <;> rfl

theorem AtStream.image (k : AtStream a i s out) (z : StreamImage a inner) :
    StreamHandle.X86_64.code (a.b.child .streamHandle) s.mem = StreamHandle.X86_64.wrapperImage ∧
    Handle.X86_64.memoryImage inner.actualEntry s.mem = StreamHandle.Linked.calleeImage os.profile := by
  apply z.image _
  intro v hit
  have eq := k.frame.outside _ (z.fixed _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtStream.linked (k : AtStream a i s out) (e : Loaded l a) :
    StreamHandle.Linked.Mounted (handleOS os).profile (handleLoad (a.calls (streamSite os.profile i)))
      s.mem.read (fun v n => ∀ i, i < n → a.executable (v + BitVec.ofNat 64 i)) := by
  have text := (k.frame.text e).wrapper
  have full : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by cases os <;> exact text
  have bind := e.located.streamMounted e.link e.incoming.1 e.geometry full
    (exec := fun v n => ∀ i, i < n → a.executable (v + BitVec.ofNat 64 i))
    (fun _ _ hit i hi => (e.executable _ (offset_in e.geometry.code hit hi)).1) i
  cases os <;> exact bind

theorem AtStream.input (k : AtStream a i s out) (g : Geometry os.profile a.b) {q : Request}
    (data : HandleData a.b (bytes s.mem) q) :
    StreamHandle.X86_64.outerInput s = ⟨word a.b.layout.table,352,word a.b.layout.stream,generation (bytes s.mem) a.b.stream⟩ := by
  have gen := Quic.HeapFree.X86_64.le32 s.mem a.b.stream (subvalid g.state g.generationInside.2)
  have table : (a.b.arena+928).toNat + 8 ≤ 2^64 := subvalid g.state (g.metadata (d := 928) (by decide))
  rw [StreamHandle.X86_64.outerInput,k.base,k.slot,read_word _ _ table,data.streamTable,
    generation,gen,BitVec.ofNat_toNat]
  have off : a.b.stream - a.b.arena = word a.b.layout.stream := by
    rw [Buffers.stream,BitVec.add_comm,BitVec.add_sub_cancel]
  rw [off]

theorem AtStream.value (k : AtStream a i s out) (g : Geometry os.profile a.b) {q : Request}
    (data : HandleData a.b (bytes s.mem) q) : StreamHandle.X86_64.expectedResult s = q.stream := by
  rw [StreamHandle.X86_64.expectedResult,k.input g data]
  exact data.streamValue

end Quic.StreamTell.X86_64
