import Proofs.QuicAckFrameRISCV64Move

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {off i : Nat}
theorem walk (e : Loaded l a) (n : Nat) (h : Moving l a k v off s t i)
    (rem : i+n = (Varint.encodeList v).length) :
    ∃ u, Runs a (walkLog .linuxRV a.b k off i n) t u ∧ Copied l a k v off s u := by
  induction n generalizing i t with
  | zero =>
    rw [Nat.add_zero] at rem
    subst i
    exact finishMove h e
  | succ n ih =>
    obtain ⟨u,r,p⟩ := move e h (by omega)
    obtain ⟨w,d,c⟩ := ih p (by omega)
    exact ⟨w,by rw [walkLog];exact r.append d,c⟩

end Quic.AckFrame.RISCV64
