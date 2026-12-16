import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64CompareDeadline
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

def writeDeadlineTrace (p : Buffers) (b : Address) :=
  [event p 304 [(.write,b+56,8)],event p 308]

theorem writeDeadline_run (e : Loaded l a)
    (h : Visiting a s i item 304) (pending : PendingTimer a.input item i)
    (value : HasWord s 28 (deadlineW a.input.x (i+1))) :
    ∃ t, Steps (buffers a).entry (writeDeadlineTrace (buffers a) (spacePtr a)) s t ∧
      Scanning a t (i+1) 196 := by
  let p := buffers a
  have f := timer_field a
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  let next := deadlineW a.input.x (i+1)
  have pc : At (a := a) l s 304 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have grant : canWrite p (spacePtr a+56) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have save := one_store8 (base := 19) (src := 28) e pc (by decide) (by decide) (by decide)
    (spacePtr a) next (spacePtr a+56) h.ptr value 56 rfl rfl grant grant.2.1
  let u := storeStep l.actualEntry 304 s (a.physical (spacePtr a+56)) 8 (next.setWidth 64)
  have cu : At (a := a) l u 308 := save.2
  have jump := one_jal (dest := 196) e cu (by decide) (-112) rfl (pc_relative _ _ rfl) (by decide)
  let t := jumpStep l.actualEntry 308 u (address l.actualEntry 196)
  have mem : bytes a t = written (bytes a s) (spacePtr a+56) next :=
    storeBytes (s := s) e (f.valid e.geometry) grant 304 next rfl
  have sp : HasWord t 2 (frame p) := jump_keeps (store_keeps h.sp (by decide) (by decide)) (by decide) (by decide)
  have done := h.toControl.store (t := t) e same f next mem sp jump.2.frame
  have saved (j : Nat) (fit : j + 8 ≤ 192) :
      wordAt (bytes a t) (slot p j) = wordAt (bytes a s) (slot p j) := by
    have w : MemoryFrame p.ram.Contains (bytes a s) (bytes a t) := by
      rw [mem]
      exact MemoryFrame.store _ _ _ (f.area e.geometry)
    exact w.stack e.geometry fit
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
  refine ⟨t,?_,⟨done.1,by rw [buffer_entry e];exact jump.2.pc,more,prog,
    jump_keeps (store_keeps (h.base) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (store_keeps (h.index) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (store_keeps (h.connPtr) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.storeStep.jumpStep,
    jump_keeps (store_keeps (h.ptr) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (store_keeps (h.number) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (store_keeps (h.delay) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (store_keeps (h.cutoff) (by decide) (by decide)) (by decide) (by decide),
    by rw [latest];exact jump_keeps (store_keeps (h.latest) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (store_keeps (h.cursor) (by decide) (by decide)) (by decide) (by decide),
    by rw [sweep];exact (saved 160 (by decide)).trans h.first,
    by rw [sweep];exact (saved 168 (by decide)).trans h.last,
    by rw [sweep];exact (saved 176 (by decide)).trans h.span,
    by rw [sweep];exact (saved 144 (by decide)).trans h.history,
    by rw [sweep];exact (saved 152 (by decide)).trans h.remaining⟩⟩
  have ptr : s.regs.get? .x19 = some (spacePtr a) := h.ptr
  unfold writeDeadlineTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,ptr,Option.getD_some,List.cons_append,List.nil_append] using save.1.append jump.1

end Quic.DetectLoss.Machine.RISCV64
