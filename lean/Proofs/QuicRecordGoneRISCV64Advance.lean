import Proofs.QuicRecordGoneRISCV64Test
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def advanceTrace (p : Buffers) : List Event :=
  [event p 200,event p 202,event p 204]

theorem advance_run (e : Loaded l a) {i : Nat}
    (h : Cursor a s i 200) (hi : i < (frames a).length) :
    ∃ t, Steps (buffers a).entry (advanceTrace (buffers a)) s t ∧
      Cursor a t (i+1) 160 ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have dec : left a i - 1 = left a (i+1) := left_dec hi
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 200 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have inc := one_addi (src := 23) (dst := 23) e pc (by decide) (by decide) (by decide)
    (framePtr a i) h.cursor 16 rfl
  rw [show sign_extend (m := 64) (16 : BitVec 12) = 16 from rfl,ptr_inc] at inc
  let u := regStep l.actualEntry 200 s 23 (framePtr a (i+1))
  have cu : At (a := a) l u 202 := inc.2
  have sub := one_addi (src := 22) (dst := 22) e cu (by decide) (by decide) (by decide)
    (left a i) (regStep_keeps (h.remaining) (by decide) (by decide) (by decide)) (-1) rfl
  rw [show sign_extend (m := 64) (-1 : BitVec 12) = -(1 : Address) from rfl,
    ← BitVec.sub_eq_add_neg,dec] at sub
  let v := regStep l.actualEntry 202 u 22 (left a (i+1))
  have cv : At (a := a) l v 204 := sub.2
  have br := one_jal (dest := 160) e cv (by decide) (-44) rfl (pc_relative _ _ rfl) (by decide)
  let t := jumpStep l.actualEntry 204 v (address l.actualEntry 160)
  have ptr : HasWord u 23 (framePtr a (i+1)) := word_set (by decide) _
  have ct : HasWord v 22 (left a (i+1)) := word_set (by decide) _
  refine ⟨t,?_,⟨⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
    by unfold AtSite;rw [buffer_entry e];exact br.2.pc,
    jump_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.recPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.ack) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.jumpStep,
    jump_keeps (regStep_keeps (ptr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps ct (by decide) (by decide)⟩,fun _ _ => rfl⟩
  unfold advanceTrace event
  rw [buffer_entry e]
  exact inc.1.append (sub.1.append br.1)

end Quic.RecordGone.RISCV64