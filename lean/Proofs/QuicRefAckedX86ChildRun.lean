import Expected.QuicRefAckedX86RawChild
import Proofs.QuicRefAckedReclaim
import Proofs.QuicStreamAckedX86
import Proofs.QuicRefAckedX86Ready
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}



theorem raw_stream_iff (i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)) :
    streamRaw a d links s t ↔ StreamAcked.X86_64.rawReturn (streamInvoke a d s i) links t := by
  have same : RawStream.stepAt a d links s = StreamAcked.X86_64.stepAt (streamInvoke a d s i) links := by
    funext u v
    unfold RawStream.stepAt StreamAcked.X86_64.stepAt
    apply congrArg Exists
    funext k
    cases k with
    | none => rfl
    | some k => cases k <;> rfl
  unfold streamRaw StreamAcked.X86_64.rawReturn
  rw [same]
  rfl

theorem streamRaw_unique {log : StreamAcked.X86_64.History} {u : Cpu}
    (path : StreamRun a d links s log t) (raw : streamRaw a d links s u) : t = u := by
  obtain ⟨i,z,eq,ready,_,first⟩ := path
  have left := (raw_stream_iff i).mp first
  have right := (raw_stream_iff i).mp raw
  rw [← eq] at left right
  exact StreamAcked.X86_64.raw_unique ready left right

theorem StreamRun.raw {log : StreamAcked.X86_64.History} (path : StreamRun a d links s log t) :
    streamRaw a d links s t := by
  obtain ⟨_,_,_,_,_,raw⟩ := path
  exact raw

theorem StreamStart.total (h : StreamStart a s) (e : Loaded l a)
    (env : StreamEnv a d links) (kind : tag a = 2) (live : answer a ≠ 0) :
    ∃ log t, ∃ i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s),
      StreamRun a d links s log t ∧ StreamAcked.X86_64.Returned (streamInvoke a d s i) t ∧
      Outcome a.input (arena a t) ∧ log.count ≤ 2048 + 2448 * a.input.offsets.length ∧
      StreamAcked.X86_64.Visible os (streamKey a.input (streamBuffers d (buffers a)) (packet a)) log := by
  obtain ⟨i,ps,lo,hi,bs,key⟩ := (h.transfer e d kind live).input
  obtain ⟨deploy,eq,ready⟩ := h.ready e env kind live i
  obtain ⟨log,t,done⟩ := StreamAcked.X86_64.total ready
  have raw := done.run ready
  rw [eq] at raw
  refine ⟨log,t,i,⟨i,deploy,eq,ready,done.path,(raw_stream_iff i).mpr raw⟩,done.abi,?_,?_,?_⟩
  · have out := (h.transfer e d kind live).outcome ps lo hi bs done.result
    change Outcome a.input (StreamAcked.Registered.stateBytes (bytes t.mem) (streamArgs a d s)) at out
    rw [h.args e d] at out
    exact out
  · rw [← ps];exact done.limit
  · have trace := done.trace
    change StreamAcked.X86_64.Visible os (StreamAcked.Registered.publicKey i) log at trace
    rw [key,h.args e d] at trace
    exact trace

end Quic.RefAcked.X86_64
