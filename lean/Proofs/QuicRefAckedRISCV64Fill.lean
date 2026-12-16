import Proofs.QuicRefAckedRISCV64Pack
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




def fillTrace (p : Buffers) : List Event :=
  [event p 80 [(.write,slot p 88,8)],event p 82 [(.write,slot p 96,8)],
   event p 84 [(.write,slot p 104,8)]]

theorem fill_run (e : Loaded l a) (h : Params a s) :
    ∃ t, Steps (buffers a).entry (fillTrace (buffers a)) s t ∧ Filled a t := by
  let p := buffers a
  let q := packet a
  have base : p.entry = l.actualEntry := buffer_entry e
  have c0 : At (a := a) l s 80 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have sp0 : HasWord s 2 (frame p) := h.sp
  have sc0 := (stackScope e 88 (by decide) (by decide)).2
  have step0 := one_store8 (base := 2) (src := 11) e c0 (by decide) (by decide) (by decide)
    (frame p) q.start (slot p 88) sp0 (h.startValue) 88 rfl rfl sc0 sc0.2.1
  let u := storeStep l.actualEntry 80 s (a.physical (slot p 88)) 8 (q.start.setWidth (8*8))
  have c1 : At (a := a) l u 82 := step0.2
  have sp1 : HasWord u 2 (frame p) := store_keeps sp0 (by decide) (by decide)
  have m0 : bytes a u = putLocal p (bytes a s) 8 q.start :=
    storeBytes (s := s) e (stackFit e.geometry (d := 88) (by decide)).2.2 sc0 80 q.start rfl
  have x0 : s.regs.get? .x2 = some (frame p) := sp0
  have sc1 := (stackScope e 96 (by decide) (by decide)).2
  have step1 := one_store8 (base := 2) (src := 12) e c1 (by decide) (by decide) (by decide)
    (frame p) q.length (slot p 96) sp1 (store_keeps (h.lengthValue) (by decide) (by decide)) 96 rfl rfl sc1 sc1.2.1
  let v := storeStep l.actualEntry 82 u (a.physical (slot p 96)) 8 (q.length.setWidth (8*8))
  have c2 : At (a := a) l v 84 := step1.2
  have sp2 : HasWord v 2 (frame p) := store_keeps sp1 (by decide) (by decide)
  have m1 : bytes a v = putLocal p (bytes a u) 16 q.length :=
    storeBytes (s := u) e (stackFit e.geometry (d := 96) (by decide)).2.2 sc1 82 q.length rfl
  have x1 : u.regs.get? .x2 = some (frame p) := sp1
  have sc2 := (stackScope e 104 (by decide) (by decide)).2
  have step2 := one_store8 (base := 2) (src := 13) e c2 (by decide) (by decide) (by decide)
    (frame p) q.fin (slot p 104) sp2 (store_keeps (store_keeps (h.finValue) (by decide) (by decide)) (by decide) (by decide)) 104 rfl rfl sc2 sc2.2.1
  let t := storeStep l.actualEntry 84 v (a.physical (slot p 104)) 8 (q.fin.setWidth (8*8))
  have c3 : At (a := a) l t 86 := step2.2
  have sp3 : HasWord t 2 (frame p) := store_keeps sp2 (by decide) (by decide)
  have m2 : bytes a t = putLocal p (bytes a v) 24 q.fin :=
    storeBytes (s := v) e (stackFit e.geometry (d := 104) (by decide)).2.2 sc2 84 q.fin rfl
  have x2 : v.regs.get? .x2 = some (frame p) := sp2
  have mem : bytes a t = fill a (bytes a s) := by rw [m2,m1,m0];rfl
  obtain ⟨saved,packed,stack⟩ := h.filled (t := t) e.geometry mem
  refine ⟨t,?_,⟨sp3,c3.frame,saved,stack.weaken fun _ => Or.inr⟩,?_,
    store_keeps (store_keeps (store_keeps (h.base) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),packed,stack,h.scratch.storeStep.storeStep.storeStep⟩
  · have path := step0.1.append (step1.1.append step2.1)
    unfold fillTrace event
    rw [buffer_entry e]
    simpa only [observe,reg,x0,x1,x2,Option.getD_some,List.cons_append,List.nil_append,slot] using path
  · unfold AtSite
    rw [buffer_entry e];exact c3.pc

end Quic.RefAcked.RISCV64
