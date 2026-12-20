import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64Iterate

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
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

variable {start : Nat} {base : Bytes} {j : Field} {i n : Nat}

open Quic.StreamFrame.Registered (Placed)

theorem copyEnd (_e : Loaded l a) (m : Moving l a base start j s i 0) :
    ∃ t, Path engine .linuxRV a.b (copyLog a.b start j i 0) s t ∧
      Active l a t (nextPC j) (start + (j.encoded a.b.q).length) ∧
      Placed base (bytes a t) (a.b.atByte start) (j.encoded a.b.q) ∧
      (j = .retire → HasWord t 22 a.b.q.sequence.toBitVec) := by
  have done : i = (j.encoded a.b.q).length := m.remaining
  exact ⟨s,.nil _,by rw [← done];exact m.active,m.filled.finish done,m.retirement⟩

theorem copyField (e : Loaded l a) (m : Moving l a base start j s i n) :
    ∃ t, Path engine .linuxRV a.b (copyLog a.b start j i n) s t ∧
      Active l a t (nextPC j) (start + (j.encoded a.b.q).length) ∧
      Placed base (bytes a t) (a.b.atByte start) (j.encoded a.b.q) ∧
      (j = .retire → HasWord t 22 a.b.q.sequence.toBitVec) := by
  induction n generalizing i s with
  | zero => exact copyEnd e m
  | succ n ih =>
    obtain ⟨u,path,step⟩ := iterateField e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

end Quic.AppFrames.RISCV64
