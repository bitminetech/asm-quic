import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Site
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
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}


theorem countRead (e : Loaded l a) (view : View (buffers a) (arena a s) m) :
    (mappedBytes (mapping a s) (listAddress a) 1).toNat =
      RangesRemove.count m (ranges (streamKey a)) := by
  rw [← view.count (tableFit a)]
  unfold RangesRemove.count arena stateBytes
  rw [← list_nat e.geometry (tableFit a)]
  rw [← list_address]
  unfold bytes mappedBytesView
  rw [if_pos (listAddress a).isLt, BitVec.ofNat_toNat]
  rfl

theorem one_count (e : Loaded l a) (h : At (a := a) l s 16)
    (has : HasWord s 5 (ptr (buffers a) (streamKey a))) :
    let b := listAddress a
    let v := (mappedBytes (mapping a s) b 1).zeroExtend 64
    let t := regStep l.actualEntry 16 s 6 v
    Tracked l.actualEntry a.callee.actualEntry [observe (address l.actualEntry 16) 16 s] s t ∧
      At (a := a) l t 20 := by
  apply one_reg e h (by decide) (by decide)
  let st := stage l.actualEntry 16 s
  have f := h.frame.trans (stage_frame a l.actualEntry 16 s)
  have read : canRead (buffers a) (listAddress a) 1 :=
    ⟨Or.inl rfl,Nat.mod_one _,Or.inl (list_head e.geometry (tableFit a))⟩
  have eq : ptr (buffers a) (streamKey a) + sign_extend (m := 64) (200#12) = listAddress a := by
    rw [list_address]
    exact field _ _ 200
  rw [← eq] at read
  obtain ⟨tr,mem,plain,_⟩ := e.loads st f _ _ read
  obtain ⟨status,mode,atStatus,mp,translation⟩ := e.translation st f
  have access := registerWidth1Read _ (stage_reads l.actualEntry 16 5 _ (by decide) has)
    plain status mode atStatus mp (e.live _ f).1 translation
    (mapping := mapping a st) ⟨⟨_,tr,mem⟩⟩ (by omega)
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run st = .ok () st := rfl
  change (execute_LOAD 200 (r 5) (r 6) true 1).run st = _
  simp only [execute_LOAD,run_bind,width]
  erw [access]
  rw [eq]
  rfl

end Quic.StreamAdvance.RISCV64
