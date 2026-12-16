import Proofs.QuicDetectLossSlotFields
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RecordFound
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

def slotPtrTrace (p : Buffers) :=
  [event p 222 [(.read,frame p+120,8)],event p 224]

theorem slotPtr_run (e : Loaded l a)
    (h : Scanning a s i 222) (word : getWork (buffers a) (bytes a s) 8 = BitVec.ofNat 64 item.offset) :
    ∃ t, Steps (buffers a).entry (slotPtrTrace (buffers a)) s t ∧ Scanning a t i 226 ∧
      HasWord t 10 (slotPtr (buffers a) item) := by
  let p := buffers a
  let v := BitVec.ofNat 64 item.offset
  have pc : At (a := a) l s 222 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have grant := (stackScope e 120 (by decide) (by decide)).1
  have rd := one_load8 (src := 2) (dst := 10) e pc (by decide) (by decide) (by decide)
    (frame p) h.sp 120 rfl (slot p 120) rfl grant
  have val : mappedBytes (mapping a s) (slot p 120) 8 = v :=
    (mappedWord (v := slot p 120) (stackFit e.geometry (d := 120) (by decide)).2.2
      (show bytes a s = bytes a s from rfl)).trans word
  dsimp only at rd
  rw [val] at rd
  let u := regStep l.actualEntry 222 s 10 v
  have cu : At (a := a) l u 224 := rd.2
  have plus := one_add (lhs := 10) (rhs := 25) (dst := 10) e cu (by decide) (by decide)
    (by decide) (by decide) v p.state (word_set (by decide) _) (regStep_keeps (h.base) (by decide) (by decide) (by decide)) rfl
  dsimp only at plus
  rw [BitVec.add_comm v p.state] at plus
  let t := regStep l.actualEntry 224 u 10 (p.state+v)
  have ct : At (a := a) l t 226 := plus.2
  refine ⟨t,?_,⟨⟨regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),ct.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact ct.pc,h.bound,h.progress,
    regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep,
    regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining⟩,word_set (by decide) _⟩
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  unfold slotPtrTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append] using rd.1.append plus.1

end Quic.DetectLoss.Machine.RISCV64
