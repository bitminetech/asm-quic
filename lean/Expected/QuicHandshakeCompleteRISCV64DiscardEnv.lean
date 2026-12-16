import Expected.QuicHandshakeCompleteRISCV64DiscardCode
import Expected.QuicDiscardSpaceRISCV64Dispatch

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

variable {l : Load .linuxRV}

structure DiscardPlacement (d : Children l) where
  calls : DiscardSpace.Registered.Children (d.load .discard)
  timer : DiscardSpace.Registered.TimerPlacement calls

/-- The same loader mappings and backing remain available after arbitrary
    changes to the lent node, caller stack and volatile register values. -/
structure SameMapping (a : Invocation) (d : Children l) (b : DiscardSpace.Machine.RISCV64.Invocation) : Prop where
  buffersEq : DiscardSpace.Machine.RISCV64.buffers b = discardBuffers (buffers a) d
  physical : b.physical = a.physical
  protectedArea : b.footprint = a.footprint
  frame : CallFrame a b.initial
  bytes : ∀ v : Address, ¬ (buffers a).ram.Contains v → ¬ ((buffers a).stackWrite .linuxRV).Contains v →
    mappedBytesView a.physical b.initial v.toNat = mappedBytesView a.physical a.initial v.toNat

/-- Only grants for the linked instruction images and platform are
    inherited. The caller separately establishes all data invariants,
    argument and saved registers, stack bounds and the return link. -/
structure NestedImages {d : Children l} (p : DiscardPlacement d)
    (b : DiscardSpace.Machine.RISCV64.Invocation) : Prop where
  space : Nonempty (DiscardSpace.Machine.RISCV64.SpaceEnv b p.calls)
  records : DiscardSpace.Machine.RISCV64.RecordEnv b p.calls
  free : DiscardSpace.Machine.RISCV64.FreeEnv b p.calls
  timer : DiscardSpace.Machine.RISCV64.TimerEnv b p.timer

structure DiscardEnv (a : Invocation) {d : Children l} (p : DiscardPlacement d) : Prop where
  code : DiscardCode a d
  images : ∀ b, SameMapping a d b → NestedImages p b

/-- Executing a discard at the fixed call site needs no assumption about
    the child result or the contents of the request. -/
def discardRaw (a : Invocation) {d : Children l} (p : DiscardPlacement d) (s t : RAMMachine) :=
  DiscardSpace.Machine.RISCV64.nestedRaw (discardBuffers (buffers a) d) p.calls s t

def DiscardRun (a : Invocation) {d : Children l} (p : DiscardPlacement d)
    (s : RAMMachine) (log : DiscardSpace.Machine.RISCV64.History) (t : RAMMachine) :=
  discardRaw a p s t ∧
  ∃ (b : DiscardSpace.Machine.RISCV64.Invocation) (z : DiscardSpace.Machine.RISCV64.Deployment (d.load .discard) b),
    b.initial = s ∧ SameMapping a d b ∧ z.calls = p.calls ∧
    DiscardSpace.Machine.RISCV64.Ready (d.load .discard) b z ∧ DiscardSpace.Machine.RISCV64.Checked b z log t

end Quic.HandshakeComplete.Machine.RISCV64
