import Proofs.QuicRefLostX86Pack
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


def fillTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 250,3,[]⟩,⟨addr p.entry 253,3,[(.write,frame p,8)]⟩,
   ⟨addr p.entry 256,4,[(.write,slot p 8,8)]⟩,⟨addr p.entry 260,4,[(.write,slot p 16,8)]⟩]

theorem fill_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Params a s) :
    ∃ t, Steps (buffers a).entry (fillTrace (buffers a)) s t ∧ Filled a t := by
  let p := buffers a
  let q := packet a
  let w := scalar p.entry s 250
  let u := scalar p.entry w 253
  let v := scalar p.entry u 256
  let t := scalar p.entry v 260
  have g := e.geometry
  have m : u.mem = putLocal p s.mem 0 q.first := by
    change s.mem.writeSize .q s.regs.rsp s.regs.rax = _
    rw [h.sp,h.startValue];simp [putLocal,localWord,slot,p,q]
  have m2 : v.mem = putLocal p u.mem 8 q.stop := by
    change u.mem.writeSize .q (s.regs.rsp + 8) s.regs.rdx = _
    rw [h.sp,h.stopValue];rfl
  have mem : t.mem = fill a s.mem := by
    change v.mem.writeSize .q (s.regs.rsp + 16) s.regs.rcx = _
    rw [m2,m,h.sp,h.finValue];rfl
  have i := h.image e
  have j : readsImage u.mem.read p.entry x86Image := by
    rw [m];exact image_preserved g i (local_frame g _ 0 (by decide) q.first)
  have k : readsImage v.mem.read p.entry x86Image := by
    rw [m2];exact image_preserved g j (local_frame g _ 8 (by decide) q.stop)
  have code := canonical_code e
  have path := scalarStep (s := s) 250 (by decide) i h.pc h.running code
    targets.space targets.lookup targets.stream (by intro bad; contradiction)
    (scalarStep (s := w) 253 (by decide) i rfl h.running code
    targets.space targets.lookup targets.stream (by intro bad;exact False.elim ((by decide : (253 : Nat) ≠ 294) bad))
    (scalarStep (s := u) 256 (by decide) j rfl h.running code
      targets.space targets.lookup targets.stream (by intro bad;exact False.elim ((by decide : (256 : Nat) ≠ 294) bad))
      (scalarStep (s := v) 260 (by decide) k rfl h.running code
        targets.space targets.lookup targets.stream (by intro bad;exact False.elim ((by decide : (260 : Nat) ≠ 294) bad)) (.stop t))))
  obtain ⟨saved,packed,stack⟩ := h.filled (t := t) g mem
  refine ⟨t,?_,⟨h.running,h.sp,h.fixed,saved,stack.weaken fun _ => Or.inr⟩,rfl,h.ptr,?_,packed,stack⟩
  · have spw : w.regs.rsi = frame p := h.sp
    have spu : u.regs.rsi = frame p := h.sp
    have spv : v.regs.rsi = frame p := h.sp
    simpa only [observe,fillTrace,spw,spu,spv,slot] using path
  · change s.regs.rsp = _
    rw [h.sp]
    cases os <;> exact (BitVec.add_zero _).symm

end Quic.RefLost.X86_64
