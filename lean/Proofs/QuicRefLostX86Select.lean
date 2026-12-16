import Proofs.QuicHeapFreeX86Control
import Proofs.QuicRefLostX86Found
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


structure Selected (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  base : s.regs.rbx = (buffers a).state
  refPtr : s.regs.rbp = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  result : s.regs.rax = answer a
  first : getLocal (buffers a) s.mem 0 = answer a

def selectTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 206,4,[(.read,frame p,8)]⟩,⟨addr p.entry 210,3,[]⟩,⟨addr p.entry 213,2,[]⟩]

theorem select_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Found a s)
    {mask : Address} (held : s.regs.r13 = mask) :
    ∃ t, Steps (buffers a).entry (selectTrace (buffers a)) s t ∧ Selected a t ∧ t.regs.r13 = mask ∧
      AtSite a t (if answer a = 0 then 282 else 215) := by
  let p := buffers a
  let u := scalar p.entry s 206
  let v := scalar p.entry u 210
  let t := scalar p.entry v 213
  have image := h.image e
  have code := canonical_code e
  have step := scalarStep (s := s) 206 (by decide) image h.pc h.running code
    targets.space targets.lookup targets.stream (by intro bad;contradiction)
    (scalarStep (s := u) 210 (by decide) image rfl h.running code
      targets.space targets.lookup targets.stream (by intro bad;contradiction)
      (scalarStep (s := v) 213 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro bad;contradiction) (.stop t)))
  have value : u.regs.rax = answer a := by
    change s.mem.readSize .q s.regs.rsp = _
    rw [h.sp]
    have rd := h.result
    unfold getLocal localWord slot at rd
    rw [BitVec.add_zero] at rd
    exact rd
  have flag : v.flags.zf = decide (answer a = 0) := by
    change (Quic.HeapFree.X86_64.logic u .q u.regs.rax).flags.zf = _
    rw [Quic.HeapFree.X86_64.flag_zero,value]
  refine ⟨t,by simpa only [selectTrace,observe,h.sp] using step,
    ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.base,h.refPtr,h.stack,value,h.result⟩,held,?_⟩
  change addr p.entry (if v.flags.zf then 282 else 215) = _
  simp only [flag,decide_eq_true_eq,p]

end Quic.RefLost.X86_64
