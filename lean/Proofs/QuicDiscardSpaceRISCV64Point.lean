import Proofs.QuicDiscardSpaceRISCV64Flags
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


structure Pointed (a : Invocation) (s : RAMMachine) (off : Nat) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry (off))
  base : HasWord s 25 ((buffers a).state)
  request : HasWord s 18 ((buffers a).request)
  connPtr : HasWord s 9 (connection a)
  scratch : Scratch s
  view : View (buffers a) (arena a s) (arena a a.initial)
  ptr : HasWord s 19 (pn a)
  success : HasWord s 10 0

def pointTrace (p : Buffers) : List Event :=
  [event p 46 [(.read,frame p + 112,8)],event p 48]

theorem point_run (e : Loaded l a) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry (pointTrace (buffers a)) s t ∧ Pointed a t 50 := by
  let p := buffers a

  have base := buffer_entry e
  have pc : At (a := a) l s 46 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have load := one_load8 (src := 2) (dst := 19) e pc (by decide) (by decide) (by decide)
    (frame p) h.sp 112 rfl (slot p 112) rfl (stackScope e 112 (by decide) (by decide)).1
  have rd : mappedBytes (mapping a s) (slot p 112) 8 = spaceResult a :=
    (mappedWord (a := a) (s := s) (stackFit e.geometry (d := 112) (by decide)).2.2 rfl).trans h.result
  dsimp only at load
  rw [rd] at load
  let u := regStep l.actualEntry 46 s 19 (spaceResult a)
  have pc1 : At (a := a) l u 48 := load.2
  have add := one_add (lhs := 19) (rhs := 9) (dst := 19) e pc1 (by decide) (by decide)
    (by decide) (by decide) (spaceResult a) (connection a) (word_set (by decide) _)
    (regStep_keeps h.connPtr (by decide) (by decide) (by decide)) rfl
  dsimp only at add
  rw [BitVec.add_comm (spaceResult a) (connection a)] at add
  let t := regStep l.actualEntry 48 u 19 (pn a)
  refine ⟨t,?_,⟨regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),add.2.frame,h.saved,h.writes⟩,
    by rw [base];exact add.2.pc,
    regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.request) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep,h.view,word_set (by decide) _,
    regStep_keeps (regStep_keeps (h.success) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩
  have sp : s.regs.get? .x2 = some (frame p) := h.sp
  unfold pointTrace event
  rw [base]
  simpa only [observe,reg,sp,Option.getD_some,List.cons_append,List.nil_append] using
    load.1.append add.1

end Quic.DiscardSpace.Machine.RISCV64
