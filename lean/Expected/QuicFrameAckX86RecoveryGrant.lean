import Expected.QuicFrameAckRecoveryLayout
import Expected.QuicFrameAckX86Issue
import Expected.QuicOnAckX86AllCalls

noncomputable section
namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.OnAck.Registered
/-- Loader and platform resources for an incoming ACK call. Register,
    argument, cursor and incoming edge facts are established by the parser. -/
structure RecoveryAccess {os : OS} (a : Invocation os) where
  text : ∀ m : Mem, Immutable os.profile a.b m.read a.initial.mem.read → Text a m
  executable : ∀ v, Executable os.profile a.b v → a.executable v ∧ canonical v = true
  canonicalReturn : canonical a.b.ret = true
  readable : ∀ v, Readable os.profile a.b v → a.readable v ∧ canonical v = true
  writable : ∀ v, Writable os.profile a.b v → a.writable v ∧ canonical v = true
  code : Code a
  gone : GoneEnv a
  detect : DetectEnv a

end Quic.OnAck.X86_64

namespace Quic.FrameAck.X86_64
open X86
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
  canon : canonical (a.b.child .recovery) = true

def RecoveryMap.invokeAt (z : RecoveryMap a) (s : Cpu) : Quic.OnAck.X86_64.Invocation os :=
  ⟨s,a.calls (recoverSite os.profile),z.calls,z.b,a.readable,a.writable,a.executable⟩

structure Recovery (a : Invocation os) extends RecoveryMap a where
  grant : ∀ s, Framed a s → Quic.OnAck.X86_64.RecoveryAccess (toRecoveryMap.invokeAt s)

variable {s : Cpu} {m : Bytes}

end Quic.FrameAck.X86_64
