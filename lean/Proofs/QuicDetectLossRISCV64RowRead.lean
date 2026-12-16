import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RowTest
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

def rowReadTrace (p : Buffers) (b : Address) := [event p 358 [(.read,b+8,8)]]

theorem rowRead_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    (h : RowScan a s i item 358 q (row :: rows) bar) :
    ∃ t, Steps (buffers a).entry (rowReadTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows))) s t ∧
      RowScan a t i item 362 q (row :: rows) bar ∧ HasWord t 29 (rowTime row) := by
  let p := buffers a
  let b := rowPtr (buffers a) a.input.ring a.input.x (row :: rows)
  have f : Field p (b+8) (rowOffset a.input.ring a.input.x (row :: rows)+8) :=
    a.input.rowField valid h.atSlot h.tail 8 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have stable := (Progress.stable (a := a.input) h.progress valid).rowWord valid store h.atSlot h.tail 8 (by decide)
  have val := ((prior_word (s := s) same e f).trans stable).trans
    (a.input.historyData valid h.atSlot h.tail).1
  have pc : At (a := a) l s 358 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have grant : canRead p (b+8) 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have rd := one_load8 (src := 5) (dst := 29) e pc (by decide) (by decide) (by decide)
    b h.addr 8 rfl (b+8) rfl grant
  dsimp only at rd
  rw [val] at rd
  let t := regStep l.actualEntry 358 s 29 (rowTime row)
  have ct : At (a := a) l t 362 := rd.2
  refine ⟨t,?_,⟨⟨⟨regStep_keeps (h.sp) (by decide) (by decide) (by decide),ct.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact ct.pc,h.atSlot,h.progress,
    regStep_keeps (h.base) (by decide) (by decide) (by decide),
    regStep_keeps (h.index) (by decide) (by decide) (by decide),
    regStep_keeps (h.connPtr) (by decide) (by decide) (by decide),
    h.scratch.regStep,
    regStep_keeps (h.ptr) (by decide) (by decide) (by decide),
    regStep_keeps (h.number) (by decide) (by decide) (by decide),
    regStep_keeps (h.delay) (by decide) (by decide) (by decide),
    regStep_keeps (h.cutoff) (by decide) (by decide) (by decide),
    regStep_keeps (h.latest) (by decide) (by decide) (by decide),
    regStep_keeps (h.cursor) (by decide) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    regStep_keeps (h.record) (by decide) (by decide) (by decide)⟩,
    h.tail,
    regStep_keeps (h.time) (by decide) (by decide) (by decide),
    regStep_keeps (h.addr) (by decide) (by decide) (by decide),
    regStep_keeps (h.count) (by decide) (by decide) (by decide),
    regStep_keeps (h.barrier) (by decide) (by decide) (by decide)⟩,word_set (by decide) _⟩
  have x : s.regs.get? .x5 = some b := h.addr
  simpa only [rowReadTrace,event,buffer_entry e,observe,reg,x,Option.getD_some] using rd.1

end Quic.DetectLoss.Machine.RISCV64
