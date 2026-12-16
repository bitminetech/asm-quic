import Expected.QuicConfirmSites
import Expected.QuicHeapFreeLinked

namespace Quic.Confirm.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
variable {pr : Profile} {l : Load pr}

def freeStart : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 32
  | .linuxRV => 112
  | _ => 96

def Buffers.freeArg (p : Buffers) (pr : Profile) :=
  p.frameBase pr + BitVec.ofNat 64 (freeStart pr)

def freeBuffers (p : Buffers) (d : Children l) : HeapFree.Registered.Buffers :=
  ⟨(d.load Site.tls).actualEntry,p.state,p.freeArg pr,p.childSP pr,continuation (d.load Site.tls),p.extent⟩

structure FreeText (p : Buffers) (d : Children l) (n : Nat) : Prop where
  regions : let b := freeBuffers p d
    let r := Region.mk b.entry n
    r.Valid ∧ p.ram.Disjoint r ∧ (p.stackRead pr).Disjoint r ∧ ¬ r.Contains b.continuation

end Quic.Confirm.Registered
