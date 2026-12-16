import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64Work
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

def stageIndexTrace (p : Buffers) := [event p 208,event p 210 [(.write,frame p+112,8)]]

theorem stageIndex_run (e : Loaded l a)
    {i : Nat} (h : Scanning a s i 208) :
    ∃ t, Steps (buffers a).entry (stageIndexTrace (buffers a)) s t ∧ Scanning a t i 212 ∧
      getWork (buffers a) (bytes a t) 0 = BitVec.ofNat 64 i := by
  let p := buffers a
  let val := BitVec.ofNat 64 i
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have pc : At (a := a) l s 208 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 208 s 10 val
  have move := move_reg (src := 22) (dst := 10) e pc (by decide) (by decide) (by decide) val h.cursor rfl
  have cu : At (a := a) l u 210 := move.2
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have grant := (stackScope e 112 (by decide) (by decide)).2
  have wr := one_store8 (base := 2) (src := 10) e cu (by decide) (by decide) (by decide)
    (frame p) val (slot p 112) sp (word_set (by decide) _) 112 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 210 u (a.physical (slot p 112)) 8 (val.setWidth 64)
  have ct' : At (a := a) l t 212 := wr.2
  have mem : bytes a t = putWork p (bytes a s) 0 val :=
    storeBytes (s := u) (v := slot p 112) e (stackFit e.geometry (d := 112) (by decide)).2.2 grant 210 val rfl
  obtain ⟨ct,view,rd⟩ := Control.workStore (t := t) e h.toControl same 0 (by decide)
    val mem (store_keeps sp (by decide) (by decide)) ct'.frame
  have keep (j : Nat) (fit : j+8 ≤ 192) (apart : 112+8 ≤ j ∨ j+8 ≤ 112) :
      wordAt (bytes a t) (slot p j) = wordAt (bytes a s) (slot p j) := by
    rw [mem]
    exact work_keep e.geometry _ 0 j (by decide) fit apart val
  refine ⟨t,?_,⟨ct,by rw [buffer_entry e];exact ct'.pc,h.bound,h.progress.reframe view,
    store_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.storeStep,
    store_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide),
    (keep 160 (by decide) (by decide)).trans h.first,
    (keep 168 (by decide) (by decide)).trans h.last,
    (keep 176 (by decide) (by decide)).trans h.span,
    (keep 144 (by decide) (by decide)).trans h.history,
    (keep 152 (by decide) (by decide)).trans h.remaining⟩,rd⟩
  have x : u.regs.get? .x2 = some (frame p) := sp
  unfold stageIndexTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append] using move.1.append wr.1

end Quic.DetectLoss.Machine.RISCV64
