import Expected.QuicStreamResetLocalX86Entry
import Expected.QuicStreamResetLocalSite

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

/-- Static load and memory permissions for the drop, receiver and allocator.
    No assumptions are made about the outcome of any of these calls. -/
structure Access {os : OS} (a : Invocation os) (d : D.Links os.profile) : Prop where
  site : Site (buffers a) a.callee a.initial.mem.read
  dispatch : D.Dispatch a.callee ((buffers a).drop os.profile) d a.initial.mem.read
  wrapperImage : readsImage a.initial.mem.read a.callee.actualEntry StreamDrop.Registered.x86Image
  calleeImage : Quic.HeapFree.X86_64.HasImage a.heapLoad.actualEntry a.initial.mem
  codeExecutable : ∀ v, (((buffers a).drop os.profile).code os.profile).Contains v ∨
    (((buffers a).drop os.profile).callee os.profile).Contains v → a.executable v ∧ canonical v = true
  canonicalReceive : canonical (a.callee.actualEntry + 128) = true
  readable : ∀ v, ((buffers a).drop os.profile).stateRegion.Contains v ∨ ((buffers a).drop os.profile).offsetRegion.Contains v ∨
    (((buffers a).drop os.profile).stackRead os.profile).Contains v → a.readable v ∧ canonical v = true
  writable : ∀ v, ((buffers a).drop os.profile).stateRegion.Contains v ∨
    (((buffers a).drop os.profile).stackWrite os.profile).Contains v → a.writable v ∧ canonical v = true
  rxReceiverCode : readsImage a.initial.mem.read d.receiver.actualEntry StreamDropRx.Registered.x86Image
  rxCodeExecutable : ∀ v, ((D.receiveBuffers os.profile ((buffers a).drop os.profile)).code os.profile).Contains v ∨
    ((D.receiveBuffers os.profile ((buffers a).drop os.profile)).callee os.profile).Contains v → a.executable v ∧ canonical v = true
  rxCanonicalReturn : canonical (continuation d.receiver) = true
  rxReadable : ∀ v, (D.receiveBuffers os.profile ((buffers a).drop os.profile)).stateRegion.Contains v ∨ (D.receiveBuffers os.profile ((buffers a).drop os.profile)).offsetRegion.Contains v ∨
    ((D.receiveBuffers os.profile ((buffers a).drop os.profile)).stackRead os.profile).Contains v → a.readable v ∧ canonical v = true
  rxWritable : ∀ v, (D.receiveBuffers os.profile ((buffers a).drop os.profile)).stateRegion.Contains v ∨
    ((D.receiveBuffers os.profile ((buffers a).drop os.profile)).stackWrite os.profile).Contains v → a.writable v ∧ canonical v = true

structure Ready {os : OS} (l : Load os.profile) (a : Invocation os) : Prop where
  loaded : Loaded l a
  access : ∃ d, Access a d

end Quic.StreamResetLocal.X86_64
