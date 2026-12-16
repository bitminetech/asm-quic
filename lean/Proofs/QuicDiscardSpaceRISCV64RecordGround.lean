import Expected.QuicDiscardSpaceRISCV64RecordRun
import Proofs.QuicDropSpaceRecordsRISCV64Equal
import Expected.QuicDiscardSpaceRISCV64RecordEnv
import Proofs.QuicDiscardSpaceRISCV64RecordAdmit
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
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}

open Quic.DropSpaceRecords.RISCV64 (Guest writer writable outAt)
open Quic.Vget (relativeAddress)

theorem recordRaw_unique {u} (left : recordRaw a d s t) (right : recordRaw a d s u) :
    t = u := SetLossTimer.RFC9002.First.unique left right

theorem guest_sp (a : Invocation) (d : Children l) (s : RAMMachine) :
    (recordGuest a d s).stack = frame (buffers a) := by
  change frame (buffers a) - (0#64) = _
  exact BitVec.sub_zero _

theorem guest_aligned (e : Loaded l a) (d : Children l) (s : RAMMachine) :
    (recordGuest a d s).fp.toNat % 16 = 0 := by
  let g := recordGuest a d s
  have room : 128 ≤ g.stack.toNat := (record_stack e.geometry d).1
  have aligned : g.stack.toNat % 16 = 0 := record_align e
  change (g.stack - 128).toNat % 16 = 0
  rw [BitVec.toNat_sub_of_le room]
  change (g.stack.toNat - 128) % 16 = 0
  omega

theorem guest_stack (e : Loaded l a) (d : Children l) (s : RAMMachine) :
    inside ((buffers a).stackWrite .linuxRV) (recordGuest a d s).fp 128 :=
  (record_stack e.geometry d).2.1

theorem guest_slot (e : Loaded l a) (d : Children l) (s : RAMMachine)
    {i : Nat} (bound : i < 16) :
    canWrite (buffers a) (DropSpaceRecords.RISCV64.slot (recordGuest a d s) (8 * i)) 8 := by
  let g := recordGuest a d s
  have sub := guest_stack e d s
  have v : (Region.mk g.fp 128).Valid :=
    Nat.le_trans sub.2 (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ 0) _)
      e.geometry.stackValid)
  have fit : 8 * i+8 ≤ 128 := by omega
  have eq := offset_nat v fit (by decide)
  have al := guest_aligned e d s
  have insideFrame := inside_offset v fit (by decide)
  refine ⟨.inr (.inr rfl),?_,.inr ⟨Nat.le_trans sub.1 insideFrame.1,Nat.le_trans insideFrame.2 sub.2⟩⟩
  change (g.fp + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0
  change g.fp.toNat % 16 = 0 at al
  rw [eq];change (g.fp.toNat + 8 * i) % 8 = 0;omega

theorem guest_writer (e : Loaded l a) {v : Address} (used : writer (recordGuest a d s) v) :
    canWrite (buffers a) v 8 := by
  rcases used with ⟨i,hi,rfl⟩|⟨i,hi,al,rfl⟩
  · exact guest_slot e d s hi
  have fit := inside_offset e.geometry.stateValid (show i+8 ≤ (buffers a).ram.size from hi) (by decide)
  refine ⟨.inr (.inr rfl),?_,.inl fit⟩
  change ((buffers a).ram.base + BitVec.ofNat 64 i).toNat % 8 = 0
  rw [offset_nat e.geometry.stateValid (show i+8 ≤ (buffers a).ram.size from hi) (by decide)]
  have aligned : (buffers a).ram.base.toNat % 8 = 0 := e.geometry.aligned.1
  omega

end Quic.DiscardSpace.Machine.RISCV64
