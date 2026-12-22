import Expected.QuicFrameAckARM64Issue
import Expected.QuicFrameAckRecoveryLayout
import Expected.QuicOnAckARM64AllCalls

noncomputable section
namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.OnAck.Registered
/-- Loader and platform resources for an incoming ACK call. Register,
    argument, cursor and incoming edge facts are established by the parser. -/
structure RecoveryAccess {os : OS} (a : Invocation os) where
  text : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → Text a m
  executable : ∀ v n, inside (a.b.code os.profile) v n →
    a.initial.mem.canExec v n = true
  readable : ∀ v n, reads os.profile a.b v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, writes os.profile a.b v n → a.initial.mem.canWrite v n = true
  code : Code a
  gone : GoneEnv a
  detect : DetectEnv a

end Quic.OnAck.ARM64

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapAlloc (Bytes)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

structure RecoveryMap (a : Invocation os) where
  b : OnAck.Registered.Buffers
  layout : RecoveryLayout os.profile a.b b
  ret : b.ret = resume a.b .recover
  calls : OnAck.Registered.Calls os.profile
  nested : OnAck.Registered.Resolved (a.calls (recoverSite os.profile)) calls
  targets : ∀ i, b.child (OnAck.Registered.callSite i).kind = (calls i).actualEntry
  geometry : OnAck.Registered.Geometry os.profile b

def RecoveryMap.invokeAt (z : RecoveryMap a) (s : Arm64.State) : Quic.OnAck.ARM64.Invocation os :=
  ⟨s,a.calls (recoverSite os.profile),z.calls,z.b⟩

structure Recovery (a : Invocation os) extends RecoveryMap a where
  grant : ∀ s, Framed a s → Quic.OnAck.ARM64.RecoveryAccess (toRecoveryMap.invokeAt s)

variable {s : Arm64.State} {m : Bytes}

end Quic.FrameAck.ARM64
