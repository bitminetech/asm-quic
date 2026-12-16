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



theorem reset5 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 124 m) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 124,event (buffers a) 126 [(.write,pn a + 48,8)]] s t ∧
      ResetAt a t 130 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 48) noneWord) := by
  let p := buffers a
  have field : Field p (pn a + 48) (DiscardSpace.space (req a) + 48) := pn_field a 48 (by decide) (by decide)
  have base := buffer_entry e
  have here : At (a := a) l s 124 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have set := one_addi (src := 0) (dst := 5) e here (by decide) (by decide) (by decide)
    0 rfl 4095 rfl
  let u := regStep l.actualEntry 124 s 5 (-1)
  have cu : At (a := a) l u 126 := set.2
  have ones : HasWord u 5 (-1) := word_set (by decide) _
  have ptr : HasWord u 19 (pn a) := regStep_keeps (h.ptr) (by decide) (by decide) (by decide)
  have scope : canWrite p (pn a + 48) 8 :=
    ⟨by decide,field.aligned e.geometry,.inl (field.area e.geometry)⟩
  have run := one_store8 (base := 19) (src := 5) e cu (by decide) (by decide) (by decide)
    (pn a) (-1) (pn a + 48) ptr ones 48 rfl (rfl) scope scope.2.1
  let t := storeStep l.actualEntry 126 u (a.physical (pn a + 48)) 8 ((-1) : Address)
  have atEnd : At (a := a) l t 130 := run.2
  have mem : bytes a t = written (bytes a s) (pn a + 48) (-1) :=
    storeBytes (s := u) (v := pn a + 48) e (field.valid e.geometry) scope 126 (-1) rfl
  have sp : HasWord t 2 (frame p) := store_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide)
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field (-1) mem sp atEnd.frame
  rw [word_bytes] at view
  refine ⟨t,?_,c,?_,store_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),store_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    TimerRegs.stored (h.timerRegs.set (by decide) (by decide)),
    fun _ => store_keeps ones (by decide) (by decide),view⟩
  · have loc : u.regs.get? .x19 = some (pn a) := ptr
    unfold event
    rw [show (buffers a).entry = l.actualEntry from base]
    simpa only [observe,reg,loc,Option.getD_some,List.cons_append,List.nil_append] using set.1.append run.1
  · unfold AtSite
    rw [base]
    exact atEnd.pc

theorem reset6 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 130 m) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 130 [(.write,pn a + 56,8)]] s t ∧
      ResetAt a t 134 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 56) noneWord) := by
  let p := buffers a
  have field : Field p (pn a + 56) (DiscardSpace.space (req a) + 56) := pn_field a 56 (by decide) (by decide)
  have base := buffer_entry e
  have here : At (a := a) l s 130 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have ones : HasWord s 5 (-1) := h.ones (by decide)
  have ptr : HasWord s 19 (pn a) := h.ptr
  have scope : canWrite p (pn a + 56) 8 :=
    ⟨by decide,field.aligned e.geometry,.inl (field.area e.geometry)⟩
  have run := one_store8 (base := 19) (src := 5) e here (by decide) (by decide) (by decide)
    (pn a) (-1) (pn a + 56) ptr ones 56 rfl (rfl) scope scope.2.1
  let t := storeStep l.actualEntry 130 s (a.physical (pn a + 56)) 8 ((-1) : Address)
  have atEnd : At (a := a) l t 134 := run.2
  have mem : bytes a t = written (bytes a s) (pn a + 56) (-1) :=
    storeBytes (s := s) (v := pn a + 56) e (field.valid e.geometry) scope 130 (-1) rfl
  have sp : HasWord t 2 (frame p) := store_keeps (h.sp) (by decide) (by decide)
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field (-1) mem sp atEnd.frame
  rw [word_bytes] at view
  refine ⟨t,?_,c,?_,store_keeps (h.base) (by decide) (by decide),
    store_keeps (h.connPtr) (by decide) (by decide),store_keeps (h.ptr) (by decide) (by decide),
    TimerRegs.stored h.timerRegs,
    fun _ => store_keeps ones (by decide) (by decide),view⟩
  · have loc : s.regs.get? .x19 = some (pn a) := ptr
    unfold event
    rw [show (buffers a).entry = l.actualEntry from base]
    simpa only [observe,reg,loc,Option.getD_some,List.cons_append,List.nil_append] using run.1
  · unfold AtSite
    rw [base]
    exact atEnd.pc

theorem reset7 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 134 m) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 134 [(.write,pn a + 64,8)]] s t ∧
      ResetAt a t 138 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 64) noneWord) := by
  let p := buffers a
  have field : Field p (pn a + 64) (DiscardSpace.space (req a) + 64) := pn_field a 64 (by decide) (by decide)
  have base := buffer_entry e
  have here : At (a := a) l s 134 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have ones : HasWord s 5 (-1) := h.ones (by decide)
  have ptr : HasWord s 19 (pn a) := h.ptr
  have scope : canWrite p (pn a + 64) 8 :=
    ⟨by decide,field.aligned e.geometry,.inl (field.area e.geometry)⟩
  have run := one_store8 (base := 19) (src := 5) e here (by decide) (by decide) (by decide)
    (pn a) (-1) (pn a + 64) ptr ones 64 rfl (rfl) scope scope.2.1
  let t := storeStep l.actualEntry 134 s (a.physical (pn a + 64)) 8 ((-1) : Address)
  have atEnd : At (a := a) l t 138 := run.2
  have mem : bytes a t = written (bytes a s) (pn a + 64) (-1) :=
    storeBytes (s := s) (v := pn a + 64) e (field.valid e.geometry) scope 134 (-1) rfl
  have sp : HasWord t 2 (frame p) := store_keeps (h.sp) (by decide) (by decide)
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field (-1) mem sp atEnd.frame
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
