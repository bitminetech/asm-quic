import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RowRead
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

def rowCompareTrace (p : Buffers) := [event p 362]

theorem rowCompare_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) (h : RowScan a s i item 362 q (row :: rows) bar)
    (stamp : HasWord s 29 (rowTime row)) :
    ∃ t, Steps (buffers a).entry (rowCompareTrace (buffers a)) s t ∧
      RowScan a t i item (if pkt.timeSent ≤ row.timeSent then 386 else 366) q (row :: rows) bar ∧
      HasWord t 29 (rowTime row) := by
  let p := buffers a
  have sent := (a.input.packetValues valid h.atSlot live).2.2
  have time := (a.input.historyData valid h.atSlot h.tail).2.1
  have pc : At (a := a) l s 362 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have br := one_branch (lhs := 29) (rhs := 7) (target := 386) e pc (by decide)
    .ge 24 (rowTime row) (packetTimeW a.input item) (by decide) (by decide)
    stamp h.time rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [ge_test,decide_eq_true_eq,time,sent] at br
  unfold rowCompareTrace event
  rw [buffer_entry e]
  by_cases test : pkt.timeSent ≤ row.timeSent
  · rw [if_pos test,if_pos test] at br
    rw [if_pos test]
    exact ⟨_,br.1,
      ⟨⟨⟨jump_keeps (h.sp) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    jump_keeps (h.base) (by decide) (by decide),
    jump_keeps (h.index) (by decide) (by decide),
    jump_keeps (h.connPtr) (by decide) (by decide),
    h.scratch.jumpStep,
    jump_keeps (h.ptr) (by decide) (by decide),
    jump_keeps (h.number) (by decide) (by decide),
    jump_keeps (h.delay) (by decide) (by decide),
    jump_keeps (h.cutoff) (by decide) (by decide),
    jump_keeps (h.latest) (by decide) (by decide),
    jump_keeps (h.cursor) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    jump_keeps (h.record) (by decide) (by decide)⟩,
    h.tail,
    jump_keeps (h.time) (by decide) (by decide),
    jump_keeps (h.addr) (by decide) (by decide),
    jump_keeps (h.count) (by decide) (by decide),
    jump_keeps (h.barrier) (by decide) (by decide)⟩, jump_keeps (stamp) (by decide) (by decide)⟩
  · rw [if_neg test,if_neg test] at br
    rw [if_neg test]
    exact ⟨_,br.1,
      ⟨⟨⟨skip_keeps (h.sp) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    skip_keeps (h.base) (by decide) (by decide),
    skip_keeps (h.index) (by decide) (by decide),
    skip_keeps (h.connPtr) (by decide) (by decide),
    h.scratch.skipStep,
    skip_keeps (h.ptr) (by decide) (by decide),
    skip_keeps (h.number) (by decide) (by decide),
    skip_keeps (h.delay) (by decide) (by decide),
    skip_keeps (h.cutoff) (by decide) (by decide),
    skip_keeps (h.latest) (by decide) (by decide),
    skip_keeps (h.cursor) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    skip_keeps (h.record) (by decide) (by decide)⟩,
    h.tail,
    skip_keeps (h.time) (by decide) (by decide),
    skip_keeps (h.addr) (by decide) (by decide),
    skip_keeps (h.count) (by decide) (by decide),
    skip_keeps (h.barrier) (by decide) (by decide)⟩, skip_keeps (stamp) (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64
