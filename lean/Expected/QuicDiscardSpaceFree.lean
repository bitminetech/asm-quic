import Expected.QuicDiscardSpaceSites
import Expected.QuicHeapFreeLinked

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
variable {pr : Profile} {l : Load pr}

inductive BufferKind where
  | send | receive
  deriving DecidableEq

def BufferKind.site : BufferKind → Site
  | .send => .tx
  | .receive => .rx

def BufferKind.field : BufferKind → Nat
  | .send => 368
  | .receive => 392

def freeBuffers (p : Buffers) (d : Children l) (k : BufferKind) : HeapFree.Registered.Buffers :=
  ⟨(d.load k.site).actualEntry,p.state,p.arg pr,p.childSP pr,continuation (d.load k.site),p.extent⟩

structure FreeText (p : Buffers) (d : Children l) (n : Nat) : Prop where
  regions : ∀ k : BufferKind, let b := freeBuffers p d k
    let r := Region.mk b.entry n
    r.Valid ∧ p.ram.Disjoint r ∧ (p.stackRead pr).Disjoint r ∧ ¬ r.Contains b.continuation

end Quic.DiscardSpace.Registered
