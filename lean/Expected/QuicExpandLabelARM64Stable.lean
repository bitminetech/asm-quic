import Expected.QuicStreamAdvanceARM64Memory
import Expected.QuicExpandLabelARM64Entry
namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {os : OS} {base a p : Address} {s t u : State}



def saves (s : State) : Nat → Memory
  | 0 => s.mem
  | n+1 =>
    let i := if n = 0 then 29 else 17+2*n
    ((saves s n).write64 (slotAddr (stack s) (2*n)) (reg s (BitVec.ofNat 5 i))).write64
      (slotAddr (stack s) (2*n+1)) (reg s (BitVec.ofNat 5 (i+1)))

def protectedAt (s : State) (p : Address) :=
  free s p ∨ (s.sp.toNat-112 ≤ p.toNat ∧ p.toNat < s.sp.toNat-16)

structure Stable (s : State) (m : Memory) : Prop where
  keep : Quic.StreamAdvance.ARM64.MemoryFrame (fun _ => True) s.mem m
  frame : ∀ p, protectedAt s p → m.cells p = (saves s 6).cells p

end Quic.ExpandLabel.ARM64
