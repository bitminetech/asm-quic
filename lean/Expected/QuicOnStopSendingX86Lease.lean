import Expected.QuicOnStopSendingX86Children
import Expected.QuicOnStopSendingKey


namespace Quic.OnStopSending.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStopSending.Registered

variable {os : OS}

/-- Static stack, code and permission grants. The machine arguments,
    queue ownership and return address are established at the call. -/
structure DropPlatform (a : Invocation os) (u : Cpu) : Prop where
  layout : StreamDrop.Registered.Geometry os.profile (a.b.drop os.profile)
  dispatch : StreamDrop.Registered.Dispatch a.calls.drop (a.b.drop os.profile) a.calls.receive u.mem.read
  wrapperImage : readsImage u.mem.read a.calls.drop.actualEntry StreamDrop.Registered.x86Image
  calleeImage : Quic.HeapFree.X86_64.HasImage a.calls.release.actualEntry u.mem
  codeExecutable : ∀ v, ((a.b.drop os.profile).code os.profile).Contains v ∨
    ((a.b.drop os.profile).callee os.profile).Contains v → a.executable v ∧ canonical v = true
  canonicalReceive : canonical (a.calls.drop.actualEntry + 128) = true
  readable : ∀ v, (a.b.drop os.profile).stateRegion.Contains v ∨ (a.b.drop os.profile).offsetRegion.Contains v ∨
    ((a.b.drop os.profile).stackRead os.profile).Contains v → a.readable v ∧ canonical v = true
  writable : ∀ v, (a.b.drop os.profile).stateRegion.Contains v ∨
    ((a.b.drop os.profile).stackWrite os.profile).Contains v → a.writable v ∧ canonical v = true
  rxReceiverCode : readsImage u.mem.read a.calls.receive.receiver.actualEntry StreamDropRx.Registered.x86Image
  rxCodeExecutable : ∀ v, ((StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).code os.profile).Contains v ∨
    ((StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).callee os.profile).Contains v → a.executable v ∧ canonical v = true
  rxCanonicalReturn : canonical (StreamDrop.Registered.continuation a.calls.receive.receiver) = true
  rxReadable : ∀ v, (StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).stateRegion.Contains v ∨ (StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).offsetRegion.Contains v ∨
    ((StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).stackRead os.profile).Contains v → a.readable v ∧ canonical v = true
  rxWritable : ∀ v, (StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).stateRegion.Contains v ∨
    ((StreamDrop.Registered.receiveBuffers os.profile (a.b.drop os.profile)).stackWrite os.profile).Contains v → a.writable v ∧ canonical v = true

def DropLease (a : Invocation os) := ∀ u : Cpu,
  Immutable os.profile a.b u.mem.read a.initial.mem.read →
    DropPlatform a u

end Quic.OnStopSending.X86_64
