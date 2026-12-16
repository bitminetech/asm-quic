import Expected.QuicHandshakeCompleteRISCV64Invocation
import Proofs.QuicHandshakeCompleteRISCV64Fetch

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

theorem Steps.append {base : Address} {s u t : RAMMachine} {xs ys}
    (left : Steps base xs s u) (right : Steps base ys u t) : Steps base (xs ++ ys) s t := by
  induction left with
  | stop => exact right
  | wrapper site pc step _ ih =>
    exact .wrapper site pc step (ih right)

end Quic.HandshakeComplete.Machine.RISCV64
