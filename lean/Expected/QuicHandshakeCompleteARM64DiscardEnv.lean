import Expected.QuicHandshakeCompleteARM64DiscardCode
import Expected.QuicDiscardSpaceARM64Dispatch

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

variable {os : OS} {l : Load os.profile}

structure DiscardPlacement (d : Children l) where
  calls : DiscardSpace.Registered.Children (d.load .discard)
  timer : DiscardSpace.Registered.TimerPlacement calls

/-- The same loader mappings and backing remain available after arbitrary
    changes to the lent node, caller stack and volatile register values. -/
structure SameMapping (a : Invocation os) (d : Children l) (b : DiscardSpace.Machine.ARM64.Invocation os) : Prop where
  buffersEq : DiscardSpace.Machine.ARM64.buffers b = discardBuffers (buffers a) d
  permissions : ∀ v, b.initial.mem.perm v = a.initial.mem.perm v
  readable : ∀ v n, a.initial.mem.canRead v n = true → b.initial.mem.canRead v n = true
  bytes : ∀ v, ¬ (buffers a).ram.Contains v → ¬ ((buffers a).stackWrite os.profile).Contains v →
    b.initial.mem.read8 v = a.initial.mem.read8 v

/-- Only grants for the linked instruction images and platform are
    inherited. The caller separately establishes all data invariants,
    argument and saved registers, stack bounds and the return link. -/
structure NestedImages {d : Children l} (p : DiscardPlacement d)
    (b : DiscardSpace.Machine.ARM64.Invocation os) : Prop where
  space : DiscardSpace.Machine.ARM64.SpaceEnv b p.calls
  records : DiscardSpace.Machine.ARM64.RecordEnv b p.calls
  free : DiscardSpace.Machine.ARM64.FreeEnv b p.calls
  timer : DiscardSpace.Machine.ARM64.TimerEnv b p.timer

structure DiscardEnv (a : Invocation os) {d : Children l} (p : DiscardPlacement d) : Prop where
  code : DiscardCode a d
  images : ∀ b, SameMapping a d b → NestedImages p b

/-- Executing a discard at the fixed call site needs no assumption about
    the child result or the contents of the request. -/
def discardRaw (a : Invocation os) {d : Children l} (p : DiscardPlacement d) (s t : State) :=
  DiscardSpace.Machine.ARM64.nestedRaw (discardBuffers (buffers a) d) p.calls s t

def DiscardRun (a : Invocation os) {d : Children l} (p : DiscardPlacement d)
    (s : State) (log : DiscardSpace.Machine.ARM64.History) (t : State) :=
  discardRaw a p s t ∧
  ∃ (b : DiscardSpace.Machine.ARM64.Invocation os) (z : DiscardSpace.Machine.ARM64.Deployment (d.load .discard) b),
    b.initial = s ∧ SameMapping a d b ∧ z.calls = p.calls ∧
    DiscardSpace.Machine.ARM64.Ready (d.load .discard) b z ∧ DiscardSpace.Machine.ARM64.Checked b z log t

end Quic.HandshakeComplete.Machine.ARM64
