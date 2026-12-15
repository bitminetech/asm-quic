import Proofs.QuicStreamAdvanceRISCV64Loans
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

theorem removeWord (e : Loaded l a) {v : Address}
    (atCell : Quic.RangesRemove.RISCV64.SpaceWord 6 (listAddress a) v) :
    canRead (buffers a) v 8 ∧ canWrite (buffers a) v 8 ∧
      inside (buffers a).stateRegion v 8 := by
  obtain ⟨i,half,bound,edge,rfl⟩ := atCell
  have fit := list_cell e.geometry (tableFit a) bound edge
  have div : (listAddress a + 8 + BitVec.ofNat 64 (16 * i) + half).toNat % 8 = 0 := by
    have h : (listAddress a).toNat % 8 = 0 := (list_store e).1.2.1
    have valid : (Region.mk (listAddress a) 104).Valid := list_valid e.geometry (tableFit a)
    have lim : (listAddress a).toNat + 104 ≤ 2^64 := valid
    rcases edge with rfl | rfl <;> simp [BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 16 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (listAddress a).toNat + 8 < 2^64 by omega),
      Nat.mod_eq_of_lt (show (listAddress a).toNat + 8 + 16 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (listAddress a).toNat + 8 + 16 * i + 8 < 2^64 by omega)] <;> omega
  exact ⟨⟨Or.inr (Or.inr rfl),div,Or.inl fit⟩,⟨Or.inr rfl,div,Or.inl fit⟩,fit⟩

theorem request_addr (p : Buffers) : p.sp - 32 = slot p 16 := by
  unfold slot frame
  bv_omega

theorem request_mem (e : Loaded l a) {v : Address}
    (arg : v = (buffers a).sp - 32 ∨ v = (buffers a).sp - 32 + 8) :
    canRead (buffers a) v 8 := by
  rw [request_addr] at arg
  rcases arg with rfl | rfl
  · exact (stackScope e 16 (by decide) (by decide)).1
  · rw [show slot (buffers a) 16 + 8 = slot (buffers a) 24 by unfold slot;bv_omega]
    exact (stackScope e 24 (by decide) (by decide)).1

theorem removeWordGrant (e : Loaded l a) {t : RAMMachine} (f : CallFrame a t)
    {v : Address} (w : canWrite (buffers a) v 8) : OrdinaryWordWrite t v (a.physical v) := by
  have g := e.stores t f _ _ w
  obtain ⟨status,mode,hs,mprv,trans⟩ := e.translation t f
  exact ⟨g.trans,g.permit,g.data,g.unmasked,⟨_,hs,mprv⟩,(e.live t f).1,⟨mode,trans⟩⟩

end Quic.StreamAdvance.RISCV64
