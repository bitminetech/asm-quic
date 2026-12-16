import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64CompareDeadline
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

def writeDeadlineTrace (p : Buffers) (b : Address) : List Event :=
  [⟨p.entry+356,4,[(.write,b+56,8)]⟩,⟨p.entry+360,4,[]⟩]

theorem writeDeadline_run (e : Loaded l a)
    (h : Visiting a s i item 356) (pending : PendingTimer a.input item i)
    (value : reg s 12 = deadlineW a.input.x (i+1)) :
    ∃ t, Steps (buffers a).entry (writeDeadlineTrace (buffers a) (spacePtr a)) s t ∧
      Scanning a t (i+1) 220 := by
  let p := buffers a
  have f := timer_field a
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  let next := deadlineW a.input.x (i+1)
  let u : State := {s with mem := s.mem.write64 (reg s 21+56) (reg s 12),pc := s.pc+4}
  let t : State := {u with pc := u.pc+(-140)}
  have image := h.toControl.image e
  have wr : Grant s 89 := by
    change s.mem.canWrite (reg s 21+56) 8 = true
    rw [h.ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (f.area e.geometry))
  have pcu : u.pc = p.entry + 360 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry+220 := by
    change u.pc + (-140) = _
    rw [pcu,BitVec.add_assoc];rfl
  have mem : t.mem = s.mem.write64 (spacePtr a+56) next := by
    change s.mem.write64 (reg s 21+56) (reg s 12) = _
    rw [h.ptr,value]
  have keptReg (j : BitVec 5) : reg t j = reg s j := by
    simp only [reg,HeapFree.ARM64.reg,State.readReg64,show t.regs = s.regs from rfl]
  have fixed : Fixed a t := ⟨h.fixed.1,h.fixed.2⟩
  have done := h.toControl.store (t := t) e same f next mem h.running h.sp fixed
  have imageU := done.1.image e
  have path :=
    scalarStep (s := s) ⟨89,by decide⟩ image h.running h.pc wr
      (scalarStep (s := u) ⟨90,by decide⟩ imageU h.running pcu trivial (.stop t))
  have saved (j : Nat) (fit : j + 8 ≤ 176) :
      t.mem.read64 (slot p j) = s.mem.read64 (slot p j) := by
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
  refine ⟨t,?_,⟨done.1,pct,more,prog,
    (keptReg 27).trans h.base,
    (keptReg 20).trans h.index,
    (keptReg 19).trans h.connPtr,
    (keptReg 21).trans h.ptr,
    (keptReg 25).trans h.number,
    (keptReg 22).trans h.delay,
    (keptReg 23).trans h.cutoff,
    by rw [latest];exact (keptReg 26).trans h.latest,
    (keptReg 24).trans h.cursor,
    by rw [sweep];exact (saved 144 (by decide)).trans h.first,
    by rw [sweep];exact (saved 152 (by decide)).trans h.last,
    by rw [sweep];exact (saved 160 (by decide)).trans h.span,
    by rw [sweep];exact (saved 128 (by decide)).trans h.history,
    by rw [sweep];exact (saved 136 (by decide)).trans h.remaining⟩⟩
  simpa only [writeDeadlineTrace,observe,h.ptr] using path

end Quic.DetectLoss.Machine.ARM64
