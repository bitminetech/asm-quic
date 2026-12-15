import Expected.QuicStreamDropWindow
import Expected.QuicStreamDropRISCV64
import Expected.QuicStreamDropRxRISCV64
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.StreamDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

inductive FullSteps (wrapper receiver callee : Address) : List Event → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : FullSteps wrapper receiver callee [] s s
  | wrapper {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ rvSites)
      (pc : s.regs.get? .PC = some (wrapper + BitVec.ofNat 64 off))
      (executed : retire.run s = .ok true u)
      (tail : FullSteps wrapper receiver callee events u t) :
      FullSteps wrapper receiver callee (observe (wrapper + BitVec.ofNat 64 off) off s :: events) s t
  | callee {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ Quic.HeapFree.RISCV64.sites)
      (pc : s.regs.get? .PC = some (callee + BitVec.ofNat 64 off))
      (executed : Quic.HeapFree.RISCV64.retire.run s = .ok true u)
      (tail : FullSteps wrapper receiver callee events u t) :
      FullSteps wrapper receiver callee
        (Quic.HeapFree.RISCV64.observe (callee + BitVec.ofNat 64 off) off s :: events) s t
  | receiver {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ StreamDropRx.Registered.rvSites)
      (pc : s.regs.get? .PC = some (receiver + BitVec.ofNat 64 off))
      (executed : StreamDropRx.RISCV64.retire.run s = .ok true u)
      (tail : FullSteps wrapper receiver callee events u t) :
      FullSteps wrapper receiver callee (StreamDropRx.RISCV64.observe (receiver + BitVec.ofNat 64 off) off s :: events) s t

end Quic.StreamDrop.RISCV64
