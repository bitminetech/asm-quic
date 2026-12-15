import Expected.QuicStreamResetLocalARM64Entry
import Expected.QuicStreamResetLocalSite

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

/-- Static load and memory permissions for the drop, receiver and allocator.
    No assumptions are made about the outcome of any of these calls. -/
structure Access {os : OS} (a : Invocation os) (d : D.Links os.profile) : Prop where
  site : Site (buffers a) a.callee a.initial.mem.read8
  dispatch : D.Dispatch a.callee ((buffers a).drop os.profile) d a.initial.mem.read8
  wrapperImage : StreamDrop.ARM64.HasImage a.callee.actualEntry a.initial.mem
  calleeImage : Quic.HeapFree.ARM64.HasImage a.heapLoad.actualEntry a.initial.mem
  readable : ∀ v n, inside ((buffers a).drop os.profile).stateRegion v n ∨ inside ((buffers a).drop os.profile).offsetRegion v n ∨
    inside (((buffers a).drop os.profile).stackRead os.profile) v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, inside ((buffers a).drop os.profile).stateRegion v n ∨
    inside (((buffers a).drop os.profile).stackWrite os.profile) v n → a.initial.mem.canWrite v n = true
  rxReceiverCode : StreamDropRx.ARM64.HasImage d.receiver.actualEntry a.initial.mem
  rxReadable : ∀ v n, inside (D.receiveBuffers os.profile ((buffers a).drop os.profile)).stateRegion v n ∨ inside (D.receiveBuffers os.profile ((buffers a).drop os.profile)).offsetRegion v n ∨
    inside ((D.receiveBuffers os.profile ((buffers a).drop os.profile)).stackRead os.profile) v n → a.initial.mem.canRead v n = true
  rxWritable : ∀ v n, inside (D.receiveBuffers os.profile ((buffers a).drop os.profile)).stateRegion v n ∨
    inside ((D.receiveBuffers os.profile ((buffers a).drop os.profile)).stackWrite os.profile) v n → a.initial.mem.canWrite v n = true

structure Ready {os : OS} (l : Load os.profile) (a : Invocation os) : Prop where
  loaded : Loaded l a
  access : ∃ d, Access a d

end Quic.StreamResetLocal.ARM64
