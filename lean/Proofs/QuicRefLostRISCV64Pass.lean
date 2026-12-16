import Proofs.QuicRefLostTransfer
import Proofs.QuicRefLostRISCV64StreamStart
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



theorem get_word (g : Geometry .linuxRV p) (m : Bytes) (i : Nat) (fit : i+8 ≤ 32) :
    RangesAdd.readWord m ((p.arg .linuxRV).toNat + i) = getLocal p m i := by
  have nat := offset_nat g.arg_valid fit (by decide : 0 < 8)
  change (p.arg .linuxRV + BitVec.ofNat 64 i).toNat = (p.arg .linuxRV).toNat + i at nat
  have addr : localWord p i = p.arg .linuxRV + BitVec.ofNat 64 i := by
    rw [local_arg,localWord,localWord,slot,slot,Nat.add_zero,BitVec.ofNat_add,BitVec.add_assoc]
  rw [getLocal,addr]
  rw [wordAt,nat]
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  rw [← StreamAdvance.wordNat]
  exact BitVec.isLt _

theorem StreamStart.transfer (h : StreamStart a s) (e : Loaded l a)
    (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    Transfer .linuxRV a.input (packet a) (bytes a s) (answer a) := by
  refine ⟨live,rfl,?_,?_,rfl,?_⟩
  · exact h.stack.state e.geometry
  · change StreamLost.requestAt (bytes a s) ((buffers a).arg .linuxRV).toNat = packet a
    have w := get_word e.geometry (bytes a s)
    unfold StreamLost.requestAt
    have zero := w 0 (by decide)
    rw [Nat.add_zero] at zero
    rw [zero,w 8 (by decide),w 16 (by decide),
      h.packed.start,h.packed.stop,h.packed.fin]
  · change action (arena a a.initial) (req a) = _
    rw [action_for kind,perform,if_neg (show RefAcked.lookup (arena a a.initial) (req a).ref.toNat ≠ 0 from live)]
    rfl

end Quic.RefLost.RISCV64
