import Expected.QuicRefAckedARM64RawChild
import Proofs.QuicRefAckedReclaim
import Proofs.QuicStreamAckedARM64
import Proofs.QuicRefAckedARM64Ready
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}



theorem raw_stream_iff (i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)) :
    streamRaw a d links s t ↔ StreamAcked.ARM64.rawReturn (streamInvoke a d s i) links t := by
  have same : RawStream.stepAt a d links s = StreamAcked.ARM64.stepAt (streamInvoke a d s i) links := by
    funext u v
    unfold RawStream.stepAt StreamAcked.ARM64.stepAt
    apply congrArg Exists
    funext k
    cases k with
    | none => rfl
    | some k => cases k <;> rfl
  unfold streamRaw StreamAcked.ARM64.rawReturn
  rw [same]
  rfl

theorem streamRaw_unique {log : StreamAcked.ARM64.History} {u : State}
    (path : StreamRun a d links s log t) (raw : streamRaw a d links s u) : t = u := by
  obtain ⟨i,z,eq,ready,_,first⟩ := path
  have left := (raw_stream_iff i).mp first
  have right := (raw_stream_iff i).mp raw
  rw [← eq] at left right
  exact StreamAcked.ARM64.raw_unique ready left right

theorem StreamRun.raw {log : StreamAcked.ARM64.History} (path : StreamRun a d links s log t) :
    streamRaw a d links s t := by
  obtain ⟨_,_,_,_,_,raw⟩ := path
  exact raw

theorem StreamStart.total (h : StreamStart a s) (e : Loaded l a) (z : FindEnv a d)
    (env : StreamEnv a d links) (kind : tag a = 2) (live : answer a ≠ 0) :
    ∃ log t, ∃ i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s),
      StreamRun a d links s log t ∧ StreamAcked.ARM64.Returned (streamInvoke a d s i) t ∧
      Outcome a.input (arena a t) ∧ log.count ≤ 2048 + 2448 * a.input.offsets.length ∧
      StreamAcked.ARM64.Visible os (streamKey a.input (streamBuffers d (buffers a)) (packet a)) log := by
  obtain ⟨i,ps,lo,hi,bs,key⟩ := (h.transfer e d kind live).input
  obtain ⟨deploy,eq,ready⟩ := h.ready e z env kind live i
  obtain ⟨log,t,done⟩ := StreamAcked.ARM64.total ready
  have raw := done.run ready
  rw [eq] at raw
  refine ⟨log,t,i,⟨i,deploy,eq,ready,done.path,(raw_stream_iff i).mpr raw⟩,done.abi,?_,?_,?_⟩
  · have out := (h.transfer e d kind live).outcome ps lo hi bs done.result
    change Outcome a.input (StreamAcked.Registered.stateBytes (bytes t.mem) (streamArgs a d s)) at out
    rw [h.args e d] at out
    exact out
  · rw [← ps];exact done.limit
  · have trace := done.trace
    change StreamAcked.ARM64.Visible os (StreamAcked.Registered.publicKey i) log at trace
    rw [key,h.args e d] at trace
    exact trace

end Quic.RefAcked.ARM64
