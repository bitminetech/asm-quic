import Proofs.QuicDiscardSpaceRISCV64Reset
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
set_option maxHeartbeats 480000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



theorem reset0 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 104 m) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 104 [(.write,pn a + 368,8)]] s t ∧
      ResetAt a t 108 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 368) 0) := by
  let p := buffers a
  have field : Field p (pn a + 368) (DiscardSpace.space (req a) + 368) := pn_field a 368 (by decide) (by decide)
  have base := buffer_entry e
  have here : At (a := a) l s 104 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have ptr : HasWord s 19 (pn a) := h.ptr
  have scope : canWrite p (pn a + 368) 8 :=
    ⟨by decide,field.aligned e.geometry,.inl (field.area e.geometry)⟩
  have run := one_store8 (base := 19) (src := 0) e here (by decide) (by decide) (by decide)
    (pn a) 0 (pn a + 368) ptr rfl 368 rfl (rfl) scope scope.2.1
  let t := storeStep l.actualEntry 104 s (a.physical (pn a + 368)) 8 (0 : Address)
  have atEnd : At (a := a) l t 108 := run.2
  have mem : bytes a t = written (bytes a s) (pn a + 368) 0 :=
    storeBytes (s := s) (v := pn a + 368) e (field.valid e.geometry) scope 104 0 rfl
  have sp : HasWord t 2 (frame p) := store_keeps (h.sp) (by decide) (by decide)
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem sp atEnd.frame
  rw [word_bytes] at view
  refine ⟨t,?_,c,?_,store_keeps (h.base) (by decide) (by decide),
    store_keeps (h.connPtr) (by decide) (by decide),store_keeps (h.ptr) (by decide) (by decide),
    TimerRegs.stored h.timerRegs,
    (by intro no; omega),view⟩
  · have loc : s.regs.get? .x19 = some (pn a) := ptr
    unfold event
    rw [show (buffers a).entry = l.actualEntry from base]
    simpa only [observe,reg,loc,Option.getD_some,List.cons_append,List.nil_append] using run.1
  · unfold AtSite
    rw [base]
    exact atEnd.pc

theorem reset1 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 108 m) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 108 [(.write,pn a + 392,8)]] s t ∧
      ResetAt a t 112 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 392) 0) := by
  let p := buffers a
  have field : Field p (pn a + 392) (DiscardSpace.space (req a) + 392) := pn_field a 392 (by decide) (by decide)
  have base := buffer_entry e
  have here : At (a := a) l s 108 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have ptr : HasWord s 19 (pn a) := h.ptr
  have scope : canWrite p (pn a + 392) 8 :=
    ⟨by decide,field.aligned e.geometry,.inl (field.area e.geometry)⟩
  have run := one_store8 (base := 19) (src := 0) e here (by decide) (by decide) (by decide)
    (pn a) 0 (pn a + 392) ptr rfl 392 rfl (rfl) scope scope.2.1
  let t := storeStep l.actualEntry 108 s (a.physical (pn a + 392)) 8 (0 : Address)
  have atEnd : At (a := a) l t 112 := run.2
  have mem : bytes a t = written (bytes a s) (pn a + 392) 0 :=
    storeBytes (s := s) (v := pn a + 392) e (field.valid e.geometry) scope 108 0 rfl
  have sp : HasWord t 2 (frame p) := store_keeps (h.sp) (by decide) (by decide)
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem sp atEnd.frame
  rw [word_bytes] at view
  refine ⟨t,?_,c,?_,store_keeps (h.base) (by decide) (by decide),
    store_keeps (h.connPtr) (by decide) (by decide),store_keeps (h.ptr) (by decide) (by decide),
    TimerRegs.stored h.timerRegs,
    (by intro no; omega),view⟩
  · have loc : s.regs.get? .x19 = some (pn a) := ptr
    unfold event
    rw [show (buffers a).entry = l.actualEntry from base]
    simpa only [observe,reg,loc,Option.getD_some,List.cons_append,List.nil_append] using run.1
  · unfold AtSite
    rw [base]
    exact atEnd.pc

theorem reset2 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 112 m) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 112 [(.write,pn a + 376,8)]] s t ∧
      ResetAt a t 116 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 376) 0) := by
  let p := buffers a
  have field : Field p (pn a + 376) (DiscardSpace.space (req a) + 376) := pn_field a 376 (by decide) (by decide)
  have base := buffer_entry e
  have here : At (a := a) l s 112 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have ptr : HasWord s 19 (pn a) := h.ptr
  have scope : canWrite p (pn a + 376) 8 :=
    ⟨by decide,field.aligned e.geometry,.inl (field.area e.geometry)⟩
  have run := one_store8 (base := 19) (src := 0) e here (by decide) (by decide) (by decide)
    (pn a) 0 (pn a + 376) ptr rfl 376 rfl (rfl) scope scope.2.1
  let t := storeStep l.actualEntry 112 s (a.physical (pn a + 376)) 8 (0 : Address)
  have atEnd : At (a := a) l t 116 := run.2
  have mem : bytes a t = written (bytes a s) (pn a + 376) 0 :=
    storeBytes (s := s) (v := pn a + 376) e (field.valid e.geometry) scope 112 0 rfl
  have sp : HasWord t 2 (frame p) := store_keeps (h.sp) (by decide) (by decide)
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem sp atEnd.frame
  rw [word_bytes] at view
  refine ⟨t,?_,c,?_,store_keeps (h.base) (by decide) (by decide),
    store_keeps (h.connPtr) (by decide) (by decide),store_keeps (h.ptr) (by decide) (by decide),
    TimerRegs.stored h.timerRegs,
    (by intro no; omega),view⟩
  · have loc : s.regs.get? .x19 = some (pn a) := ptr
    unfold event
    rw [show (buffers a).entry = l.actualEntry from base]
    simpa only [observe,reg,loc,Option.getD_some,List.cons_append,List.nil_append] using run.1
  · unfold AtSite
    rw [base]
    exact atEnd.pc

theorem reset3 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 116 m) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 116 [(.write,pn a + 384,8)]] s t ∧
      ResetAt a t 120 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 384) 0) := by
  let p := buffers a
  have field : Field p (pn a + 384) (DiscardSpace.space (req a) + 384) := pn_field a 384 (by decide) (by decide)
  have base := buffer_entry e
  have here : At (a := a) l s 116 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have ptr : HasWord s 19 (pn a) := h.ptr
  have scope : canWrite p (pn a + 384) 8 :=
    ⟨by decide,field.aligned e.geometry,.inl (field.area e.geometry)⟩
  have run := one_store8 (base := 19) (src := 0) e here (by decide) (by decide) (by decide)
    (pn a) 0 (pn a + 384) ptr rfl 384 rfl (rfl) scope scope.2.1
  let t := storeStep l.actualEntry 116 s (a.physical (pn a + 384)) 8 (0 : Address)
  have atEnd : At (a := a) l t 120 := run.2
  have mem : bytes a t = written (bytes a s) (pn a + 384) 0 :=
    storeBytes (s := s) (v := pn a + 384) e (field.valid e.geometry) scope 116 0 rfl
  have sp : HasWord t 2 (frame p) := store_keeps (h.sp) (by decide) (by decide)
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem sp atEnd.frame
  rw [word_bytes] at view
  refine ⟨t,?_,c,?_,store_keeps (h.base) (by decide) (by decide),
    store_keeps (h.connPtr) (by decide) (by decide),store_keeps (h.ptr) (by decide) (by decide),
    TimerRegs.stored h.timerRegs,
    (by intro no; omega),view⟩
  · have loc : s.regs.get? .x19 = some (pn a) := ptr
    unfold event
    rw [show (buffers a).entry = l.actualEntry from base]
    simpa only [observe,reg,loc,Option.getD_some,List.cons_append,List.nil_append] using run.1
  · unfold AtSite
    rw [base]
    exact atEnd.pc

theorem reset4 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 120 m) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 120 [(.write,pn a + 40,8)]] s t ∧
      ResetAt a t 124 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 40) 0) := by
  let p := buffers a
  have field : Field p (pn a + 40) (DiscardSpace.space (req a) + 40) := pn_field a 40 (by decide) (by decide)
  have base := buffer_entry e
  have here : At (a := a) l s 120 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have ptr : HasWord s 19 (pn a) := h.ptr
  have scope : canWrite p (pn a + 40) 8 :=
    ⟨by decide,field.aligned e.geometry,.inl (field.area e.geometry)⟩
  have run := one_store8 (base := 19) (src := 0) e here (by decide) (by decide) (by decide)
    (pn a) 0 (pn a + 40) ptr rfl 40 rfl (rfl) scope scope.2.1
  let t := storeStep l.actualEntry 120 s (a.physical (pn a + 40)) 8 (0 : Address)
  have atEnd : At (a := a) l t 124 := run.2
  have mem : bytes a t = written (bytes a s) (pn a + 40) 0 :=
    storeBytes (s := s) (v := pn a + 40) e (field.valid e.geometry) scope 120 0 rfl
  have sp : HasWord t 2 (frame p) := store_keeps (h.sp) (by decide) (by decide)
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem sp atEnd.frame
  rw [word_bytes] at view
  refine ⟨t,?_,c,?_,store_keeps (h.base) (by decide) (by decide),
    store_keeps (h.connPtr) (by decide) (by decide),store_keeps (h.ptr) (by decide) (by decide),
    TimerRegs.stored h.timerRegs,
    (by intro no; omega),view⟩
  · have loc : s.regs.get? .x19 = some (pn a) := ptr
    unfold event
    rw [show (buffers a).entry = l.actualEntry from base]
    simpa only [observe,reg,loc,Option.getD_some,List.cons_append,List.nil_append] using run.1
  · unfold AtSite
    rw [base]
    exact atEnd.pc

end Quic.DiscardSpace.Machine.RISCV64
