import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86CompareDeadline
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}

def writeDeadlineTrace (p : Buffers) (b : Address) : List Event :=
  [⟨addr p.entry 437,5,[(.write,b+56,8)]⟩,⟨addr p.entry 442,5,[]⟩]

theorem writeDeadline_run (e : Loaded l a) (targets : Targets (buffers a))
    (h : Visiting a s i item 437) (pending : PendingTimer a.input item i)
    (value : s.regs.r8 = deadlineW a.input.x (i+1)) :
    ∃ t, Steps (buffers a).entry (writeDeadlineTrace (buffers a) (spacePtr a)) s t ∧
      Scanning a t (i+1) 291 := by
  let p := buffers a
  have f := timer_field a
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  let next := deadlineW a.input.x (i+1)
  let u : Cpu := {s with mem := s.mem.writeSize .q (s.regs.r12+56) s.regs.r8,rip := addr p.entry 442}
  let t : Cpu := {u with rip := addr p.entry 291}
  have image := h.toControl.image e
  have code := canonical_code e
  have mem : t.mem = s.mem.writeSize .q (spacePtr a+56) next := by
    change s.mem.writeSize .q (s.regs.r12+56) s.regs.r8 = _
    rw [h.ptr,value]
  have done := h.toControl.store (t := t) e same f next mem h.running h.sp h.fixed
  have imageU := done.1.image e
  have path :=
    scalarStep (s := s) 437 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 437 ≠ 708) h))
      (scalarStep (s := u) 442 (by decide) imageU rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 442 ≠ 708) h)) (.stop t))
  have saved (j : Nat) (fit : j + 8 ≤ 168) :
      t.mem.readSize .q (slot p j) = s.mem.readSize .q (slot p j) := by
    have w : MemoryFrame p.ram.Contains s.mem t.mem := by
      rw [mem]
      exact MemoryFrame.word _ _ _ fun _ hi => offset_in e.geometry.stateValid (f.area e.geometry) hi
    apply w.read64
    have inStack := e.geometry.stack_read (frameScope e.geometry j 8 fit (by decide))
    exact fun _ hi hit => e.geometry.stateApart _ hit (offset_in e.geometry.stackValid inStack hi)
  have effect := done.2
  unfold next at effect
  rw [RecordGone.Registered.sameWrite,deadline_nat] at effect
  have prog := Progress.keep h.progress h.atSlot pending.keep effect
  have more := (List.getElem?_eq_some_iff.mp h.atSlot).1
  have stays (packet : Packet) (live : item.live = some packet) : clearSlot a.input.x packet = false := by
    simpa [retireSlot,live] using pending.keep
  obtain ⟨lost,sweep⟩ := prefix_no_loss a.input.x i item h.atSlot stays
  have latest : latestLossW a.input.x (i+1) = latestLossW a.input.x i := by
    unfold latestLossW;rw [lost]
  refine ⟨t,?_,⟨done.1,rfl,more,prog,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    (saved 16 (by decide)).trans h.number,
    h.delay,
    (saved 0 (by decide)).trans h.cutoff,
    by rw [latest];exact (saved 24 (by decide)).trans h.latest,
    (saved 8 (by decide)).trans h.cursor,
    by rw [sweep];exact (saved 80 (by decide)).trans h.first,
    by rw [sweep];exact (saved 88 (by decide)).trans h.last,
    by rw [sweep];exact (saved 96 (by decide)).trans h.span,
    by rw [sweep];exact (saved 64 (by decide)).trans h.history,
    by rw [sweep];exact (saved 72 (by decide)).trans h.remaining⟩⟩
  simpa only [writeDeadlineTrace,observe,h.ptr] using path

end Quic.DetectLoss.Machine.X86_64
