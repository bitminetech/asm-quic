import Proofs.QuicDiscardSpaceSelector
import Proofs.QuicDiscardSpaceRISCV64Locate
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def space (a : Invocation) := spaceWord (bytes a a.initial) (buffers a)

structure SpaceStart (a : Invocation) (s : RAMMachine) : Prop extends Launched a .space s where
  base : HasWord s 25 ((buffers a).state)
  request : HasWord s 18 ((buffers a).request)
  connPtr : HasWord s 9 (connection a)
  arg : HasWord s 10 ((buffers a).selector)
  out : HasWord s 11 ((buffers a).arg .linuxRV)
  valid : (space a).toNat < 3
  view : View (buffers a) (arena a s) (arena a a.initial)

theorem SpaceStart.indexWord (h : SpaceStart a s) (e : Loaded l a) :
    wordAt (bytes a s) (buffers a).selector = space a := by
  let p := buffers a
  have nat := e.geometry.selector_nat
  have fit : p.selector.toNat + 8 ≤ 2^64 := e.geometry.selector_valid
  change BitVec.ofNat 64 (HeapAlloc.readLE (bytes a s) p.selector.toNat 8) =
    BitVec.ofNat 64 (HeapAlloc.readLE (bytes a a.initial) (p.request.toNat + 8) 8)
  rw [← show p.selector.toNat = p.request.toNat+8 from nat]
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have eq : (p.selector + BitVec.ofNat 64 i).toNat = p.selector.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [← eq]
  exact h.writes _ (e.geometry.selector_protected i hi)

end Quic.DiscardSpace.Machine.RISCV64
