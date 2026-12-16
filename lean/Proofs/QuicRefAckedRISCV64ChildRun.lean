import Expected.QuicRefAckedRISCV64RawChild
import Proofs.QuicRefAckedReclaim
import Proofs.QuicStreamAckedRISCV64
import Proofs.QuicRefAckedRISCV64Ready
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes a s) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}



theorem raw_stream_iff (i : StreamAcked.Registered.Input (bytes a s) (streamArgs a d s)) :
    streamRaw a d links s t ↔ StreamAcked.RISCV64.rawReturn (streamInvoke a d s i) links t := by
  have same : RawStream.stepAt a d links s = StreamAcked.RISCV64.stepAt (streamInvoke a d s i) links := by
    funext u v
    unfold RawStream.stepAt StreamAcked.RISCV64.stepAt
    apply congrArg Exists
    funext k
    cases k with
    | none => rfl
    | some k => cases k <;> rfl
  unfold streamRaw StreamAcked.RISCV64.rawReturn
  rw [same]
  rfl

theorem streamRaw_unique {log : StreamAcked.RISCV64.History} {u : RAMMachine}
    (path : StreamRun a d links s log t) (raw : streamRaw a d links s u) : t = u := by
  obtain ⟨i,z,eq,ready,_,first⟩ := path
  have left := (raw_stream_iff i).mp first
  have right := (raw_stream_iff i).mp raw
  rw [← eq] at left right
  exact StreamAcked.RISCV64.raw_unique ready left right

theorem StreamRun.raw {log : StreamAcked.RISCV64.History} (path : StreamRun a d links s log t) :
    streamRaw a d links s t := by
  obtain ⟨_,_,_,_,_,raw⟩ := path
  exact raw

theorem StreamStart.total (h : StreamStart a s) (e : Loaded l a)
    (env : StreamEnv a d links) (kind : tag a = 2) (live : answer a ≠ 0) :
    ∃ log t, ∃ i : StreamAcked.Registered.Input (bytes a s) (streamArgs a d s),
      StreamRun a d links s log t ∧ StreamAcked.RISCV64.Returned (streamInvoke a d s i) t ∧
      Outcome a.input (arena a t) ∧ log.count ≤ 2048 + 2448 * a.input.offsets.length ∧
      StreamAcked.RISCV64.Visible (streamKey a.input (streamBuffers d (buffers a)) (packet a)) log := by
  obtain ⟨i,ps,lo,hi,bs,key⟩ := (h.transfer e d kind live).input
  obtain ⟨deploy,eq,ready⟩ := h.ready e env kind live i
  obtain ⟨log,t,done⟩ := StreamAcked.RISCV64.total ready
  have raw := done.run ready
  rw [eq] at raw
  refine ⟨log,t,i,⟨i,deploy,eq,ready,done.path,(raw_stream_iff i).mpr raw⟩,done.abi,?_,?_,?_⟩
  · have out := (h.transfer e d kind live).outcome ps lo hi bs done.result
    change Outcome a.input (StreamAcked.Registered.stateBytes (bytes a t) (streamArgs a d s)) at out
    rw [h.args e d] at out
    exact out
  · rw [← ps];exact done.limit
  · have trace := done.trace
    change StreamAcked.RISCV64.Visible (StreamAcked.Registered.publicKey i) log at trace
    rw [key,h.args e d] at trace
    exact trace

end Quic.RefAcked.RISCV64
