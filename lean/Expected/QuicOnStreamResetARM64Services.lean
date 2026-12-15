import Expected.QuicStreamResetLocalARM64Complete
import Expected.QuicOnStreamResetBaseline

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

/-- Static image, mapping and permission requirements for reset and its
    nested calls. The handler constructs the argument registers, queue
    ownership, actual return address and live execution state separately. -/
structure Services {p : Profile} (ctx : Quic.OnStreamReset.Data p) (cpu : State)
    (d : D.Links p) : Prop where
  incoming : callerBinding ctx.reset ctx.buffers cpu.mem.read8
  wrapperImage : HasImage ctx.reset.actualEntry cpu.mem
  readable : ∀ v n, inside ctx.buffers.stateRegion v n ∨ inside ctx.buffers.offsetRegion v n ∨ inside ctx.buffers.errorRegion v n ∨
    inside (ctx.buffers.stackRead p) v n → cpu.mem.canRead v n = true
  writable : ∀ v n, inside ctx.buffers.stateRegion v n ∨
    inside ctx.buffers.stackWrite v n → cpu.mem.canWrite v n = true
  nested_site : Site ctx.buffers ctx.drop cpu.mem.read8
  nested_dispatch : D.Dispatch ctx.drop (ctx.buffers.drop p) d cpu.mem.read8
  nested_wrapperImage : StreamDrop.ARM64.HasImage ctx.drop.actualEntry cpu.mem
  nested_calleeImage : Quic.HeapFree.ARM64.HasImage ctx.heap.actualEntry cpu.mem
  nested_readable : ∀ v n, inside (ctx.buffers.drop p).stateRegion v n ∨ inside (ctx.buffers.drop p).offsetRegion v n ∨
    inside ((ctx.buffers.drop p).stackRead p) v n → cpu.mem.canRead v n = true
  nested_writable : ∀ v n, inside (ctx.buffers.drop p).stateRegion v n ∨
    inside ((ctx.buffers.drop p).stackWrite p) v n → cpu.mem.canWrite v n = true
  nested_rxReceiverCode : StreamDropRx.ARM64.HasImage d.receiver.actualEntry cpu.mem
  nested_rxReadable : ∀ v n, inside (D.receiveBuffers p (ctx.buffers.drop p)).stateRegion v n ∨ inside (D.receiveBuffers p (ctx.buffers.drop p)).offsetRegion v n ∨
    inside ((D.receiveBuffers p (ctx.buffers.drop p)).stackRead p) v n → cpu.mem.canRead v n = true
  nested_rxWritable : ∀ v n, inside (D.receiveBuffers p (ctx.buffers.drop p)).stateRegion v n ∨
    inside ((D.receiveBuffers p (ctx.buffers.drop p)).stackWrite p) v n → cpu.mem.canWrite v n = true

end Quic.StreamResetLocal.ARM64
