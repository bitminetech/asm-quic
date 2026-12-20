import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Iterate

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q} {j : Field} {i n : Nat}

theorem copyEnd (_e : Loaded l a) (m : Moving l a fit j s i 0) :
    ∃ t, Path engine .linuxRV a.b (copyLog a.b fit j i 0) s t ∧
      Writing l a fit t (nextPC j) (beforeField a.b.q fit j ++ j.encoded a.b.q fit) := by
  have done : i = (j.encoded a.b.q fit).length := m.remaining
  have w := m.writing
  rw [partialEnd done] at w
  exact ⟨s,.nil _,w⟩

theorem copyField (e : Loaded l a) (m : Moving l a fit j s i n) :
    ∃ t, Path engine .linuxRV a.b (copyLog a.b fit j i n) s t ∧
      Writing l a fit t (nextPC j) (beforeField a.b.q fit j ++ j.encoded a.b.q fit) := by
  induction n generalizing i s with
  | zero => exact copyEnd e m
  | succ n ih =>
    obtain ⟨u,path,step⟩ := iterateField e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

end Quic.StreamFrame.RISCV64
