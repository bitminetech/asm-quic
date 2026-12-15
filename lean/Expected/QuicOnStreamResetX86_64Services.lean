import Expected.QuicStreamResetLocalX86Complete
import Expected.QuicOnStreamResetBaseline

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

/-- Static image, mapping and permission requirements for reset and its
    nested calls. The handler constructs the argument registers, queue
    ownership, actual return address and live execution state separately. -/
structure Services {p : Profile} (ctx : Quic.OnStreamReset.Data p) (cpu : Cpu)
    (d : D.Links p) : Prop where
  incoming : callerBinding ctx.reset ctx.buffers cpu.mem.read
  wrapperImage : readsImage cpu.mem.read ctx.reset.actualEntry x86Image
  codeExecutable : ∀ v, (ctx.buffers.code p).Contains v → ctx.d.w.executable v ∧ canonical v = true
  canonicalChild : canonical ctx.drop.actualEntry = true
  canonicalReturn : canonical (continuation ctx.reset) = true
  readable : ∀ v, ctx.buffers.stateRegion.Contains v ∨ ctx.buffers.offsetRegion.Contains v ∨ ctx.buffers.errorRegion.Contains v ∨
    (ctx.buffers.stackRead p).Contains v → ctx.d.w.readable v ∧ canonical v = true
  writable : ∀ v, ctx.buffers.stateRegion.Contains v ∨
    ctx.buffers.stackWrite.Contains v → ctx.d.w.exclusive v ∧ canonical v = true
  nested_site : Site ctx.buffers ctx.drop cpu.mem.read
  nested_dispatch : D.Dispatch ctx.drop (ctx.buffers.drop p) d cpu.mem.read
  nested_wrapperImage : readsImage cpu.mem.read ctx.drop.actualEntry StreamDrop.Registered.x86Image
  nested_calleeImage : Quic.HeapFree.X86_64.HasImage ctx.heap.actualEntry cpu.mem
  nested_codeExecutable : ∀ v, ((ctx.buffers.drop p).code p).Contains v ∨
    ((ctx.buffers.drop p).callee p).Contains v → ctx.d.w.executable v ∧ canonical v = true
  nested_canonicalReceive : canonical (ctx.drop.actualEntry + 128) = true
  nested_readable : ∀ v, (ctx.buffers.drop p).stateRegion.Contains v ∨ (ctx.buffers.drop p).offsetRegion.Contains v ∨
    ((ctx.buffers.drop p).stackRead p).Contains v → ctx.d.w.readable v ∧ canonical v = true
  nested_writable : ∀ v, (ctx.buffers.drop p).stateRegion.Contains v ∨
    ((ctx.buffers.drop p).stackWrite p).Contains v → ctx.d.w.exclusive v ∧ canonical v = true
  nested_rxReceiverCode : readsImage cpu.mem.read d.receiver.actualEntry StreamDropRx.Registered.x86Image
  nested_rxCodeExecutable : ∀ v, ((D.receiveBuffers p (ctx.buffers.drop p)).code p).Contains v ∨
    ((D.receiveBuffers p (ctx.buffers.drop p)).callee p).Contains v → ctx.d.w.executable v ∧ canonical v = true
  nested_rxCanonicalReturn : canonical (continuation d.receiver) = true
  nested_rxReadable : ∀ v, (D.receiveBuffers p (ctx.buffers.drop p)).stateRegion.Contains v ∨ (D.receiveBuffers p (ctx.buffers.drop p)).offsetRegion.Contains v ∨
    ((D.receiveBuffers p (ctx.buffers.drop p)).stackRead p).Contains v → ctx.d.w.readable v ∧ canonical v = true
  nested_rxWritable : ∀ v, (D.receiveBuffers p (ctx.buffers.drop p)).stateRegion.Contains v ∨
    ((D.receiveBuffers p (ctx.buffers.drop p)).stackWrite p).Contains v → ctx.d.w.exclusive v ∧ canonical v = true

end Quic.StreamResetLocal.X86_64
