import Expected.QuicOnStopSendingARM64Children
import Expected.QuicOnStopSendingKey


namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStopSending.Registered

variable {os : OS}

/-- Static stack, code and permission grants. The machine arguments,
    queue ownership and return address are established at the call. -/
structure DropPlatform (a : Invocation os) (u : State) : Prop where
  layout : StreamDrop.Registered.Geometry os.profile (a.b.drop os.profile)
  dispatch : StreamDrop.Registered.Dispatch a.calls.drop (a.b.drop os.profile) a.calls.receive u.mem.read8
  wrapperImage : StreamDrop.ARM64.HasImage a.calls.drop.actualEntry u.mem
  calleeImage : Quic.HeapFree.ARM64.HasImage a.calls.release.actualEntry u.mem
  readable : ∀ v n, inside (a.b.drop os.profile).stateRegion v n ∨ inside (a.b.drop os.profile).offsetRegion v n ∨
    inside ((a.b.drop os.profile).stackRead os.profile) v n → u.mem.canRead v n = true
  writable : ∀ v n, inside (a.b.drop os.profile).stateRegion v n ∨
    inside ((a.b.drop os.profile).stackWrite os.profile) v n → u.mem.canWrite v n = true
  rxReceiverCode : StreamDropRx.ARM64.HasImage a.calls.receive.receiver.actualEntry u.mem
  rxReadable : ∀ v n, inside (StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).stateRegion v n ∨ inside (StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).offsetRegion v n ∨
    inside ((StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).stackRead os.profile) v n → u.mem.canRead v n = true
  rxWritable : ∀ v n, inside (StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).stateRegion v n ∨
    inside ((StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).stackWrite os.profile) v n → u.mem.canWrite v n = true

def DropLease (a : Invocation os) := ∀ u : State,
  Immutable os.profile a.b u.mem.read8 a.initial.mem.read8 → (∀ v, u.mem.perm v = a.initial.mem.perm v) →
    DropPlatform a u

end Quic.OnStopSending.ARM64
