import Expected.QuicHandshakeCompleteX86DiscardCode
import Expected.QuicDiscardSpaceX86Dispatch

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)

variable {os : OS} {l : Load os.profile}

structure DiscardPlacement (d : Children l) where
  calls : DiscardSpace.Registered.Children (d.load .discard)
  timer : DiscardSpace.Registered.TimerPlacement calls

/-- The same loader mappings and backing remain available after arbitrary
    changes to the lent node, caller stack and volatile register values. -/
structure SameMapping (a : Invocation os) (d : Children l) (b : DiscardSpace.Machine.X86_64.Invocation os) : Prop where
  buffersEq : DiscardSpace.Machine.X86_64.buffers b = discardBuffers (buffers a) d
  read : b.readable = a.readable
  write : b.writable = a.writable
  exec : b.executable = a.executable
  bytes : ∀ v, ¬ (buffers a).ram.Contains v → ¬ ((buffers a).stackWrite os.profile).Contains v →
    b.initial.mem.read v = a.initial.mem.read v

/-- Only grants for the linked instruction images and platform are
    inherited. The caller separately establishes all data invariants,
    argument and saved registers, stack bounds and the return link. -/
structure NestedImages {d : Children l} (p : DiscardPlacement d)
    (b : DiscardSpace.Machine.X86_64.Invocation os) : Prop where
  space : DiscardSpace.Machine.X86_64.SpaceEnv b p.calls
  records : DiscardSpace.Machine.X86_64.RecordEnv b p.calls
  free : DiscardSpace.Machine.X86_64.FreeEnv b p.calls
  timer : DiscardSpace.Machine.X86_64.TimerEnv b p.timer
  targets : ∀ k : DiscardSpace.Registered.Site, canonical ((DiscardSpace.Machine.X86_64.buffers b).entry + BitVec.ofNat 64 (k.target .linuxX86)) = true

structure DiscardEnv (a : Invocation os) {d : Children l} (p : DiscardPlacement d) : Prop where
  code : DiscardCode a d
  images : ∀ b, SameMapping a d b → NestedImages p b

/-- Executing a discard at the fixed call site needs no assumption about
    the child result or the contents of the request. -/
def discardRaw (a : Invocation os) {d : Children l} (p : DiscardPlacement d) (s t : Cpu) :=
  DiscardSpace.Machine.X86_64.nestedRaw (discardBuffers (buffers a) d) p.calls s t

def DiscardRun (a : Invocation os) {d : Children l} (p : DiscardPlacement d)
    (s : Cpu) (log : DiscardSpace.Machine.X86_64.History) (t : Cpu) :=
  discardRaw a p s t ∧
  ∃ (b : DiscardSpace.Machine.X86_64.Invocation os) (z : DiscardSpace.Machine.X86_64.Deployment (d.load .discard) b),
    b.initial = s ∧ SameMapping a d b ∧ z.calls = p.calls ∧
    DiscardSpace.Machine.X86_64.Ready (d.load .discard) b z ∧ DiscardSpace.Machine.X86_64.Checked b z log t

end Quic.HandshakeComplete.Machine.X86_64
