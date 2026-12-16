import Proofs.QuicRefAckedX86Pack
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


def fillTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 75,5,[(.write,slot p 8,8)]⟩,⟨addr p.entry 80,5,[(.write,slot p 16,8)]⟩,
   ⟨addr p.entry 85,5,[(.write,slot p 24,8)]⟩]

theorem fill_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Params a s) :
    ∃ t, Steps (buffers a).entry (fillTrace (buffers a)) s t ∧ Filled a t := by
  let p := buffers a
  let q := packet a
  let u := scalar p.entry s 75
  let v := scalar p.entry u 80
  let t := scalar p.entry v 85
  have g := e.geometry
  have m : u.mem = putLocal p s.mem 8 q.start := by
    change s.mem.writeSize .q (s.regs.rsp + 8) s.regs.rsi = _
    rw [h.sp,h.startValue];rfl
  have m2 : v.mem = putLocal p u.mem 16 q.length := by
    change u.mem.writeSize .q (s.regs.rsp + 16) s.regs.rdx = _
    rw [h.sp,h.lengthValue];rfl
  have mem : t.mem = fill a s.mem := by
    change v.mem.writeSize .q (s.regs.rsp + 24) s.regs.rcx = _
    rw [m2,m,h.sp,h.finValue];rfl
  have i := h.image e
  have j : readsImage u.mem.read p.entry x86Image := by
    rw [m];exact image_preserved g i (local_frame g _ 8 (by decide) q.start)
  have k : readsImage v.mem.read p.entry x86Image := by
    rw [m2];exact image_preserved g j (local_frame g _ 16 (by decide) q.length)
  have code := canonical_code e
  have path := scalarStep (s := s) 75 (by decide) i h.pc h.running code
    targets.lookup targets.stream targets.reset (by intro bad;exact False.elim ((by decide : (75 : Nat) ≠ 123) bad))
    (scalarStep (s := u) 80 (by decide) j rfl h.running code
      targets.lookup targets.stream targets.reset (by intro bad;exact False.elim ((by decide : (80 : Nat) ≠ 123) bad))
      (scalarStep (s := v) 85 (by decide) k rfl h.running code
        targets.lookup targets.stream targets.reset (by intro bad;exact False.elim ((by decide : (85 : Nat) ≠ 123) bad)) (.stop t)))
  obtain ⟨saved,packed,stack⟩ := h.filled (t := t) g mem
  refine ⟨t,?_,⟨h.running,h.sp,h.fixed,saved,stack.weaken fun _ => Or.inr⟩,rfl,h.base,packed,stack⟩
  have spu : u.regs.rsp = frame p := h.sp
  have spv : v.regs.rsp = frame p := h.sp
  simpa only [observe,fillTrace,spu,spv,h.sp,slot] using path

end Quic.RefAcked.X86_64
