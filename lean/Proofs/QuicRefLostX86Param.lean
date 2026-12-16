import Proofs.QuicRefLostX86Offset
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


structure Params (a : Invocation os) (s : Cpu) : Prop extends Live a s where
  pc : AtSite a s 250
  startValue : s.regs.rax = (packet a).first
  stopValue : s.regs.rdx = (packet a).stop
  finValue : s.regs.rcx = (packet a).fin

def paramTrace (p : Buffers) (ref : Address) : List Event :=
  [⟨addr p.entry 236,4,[(.read,ref+14,2)]⟩,⟨addr p.entry 240,3,[]⟩,⟨addr p.entry 243,4,[(.read,ref+1,1)]⟩,⟨addr p.entry 247,3,[]⟩]

theorem param_run (e : Loaded l a) (targets : Targets (buffers a)) (h : OffsetReady a s) :
    ∃ t, Steps (buffers a).entry (paramTrace (buffers a) (frameRef a)) s t ∧ Params a t := by
  let p := buffers a
  let u := scalar p.entry s 236
  let w := scalar p.entry u 240
  let v := scalar p.entry w 243
  let t := scalar p.entry v 247
  have image := h.image e
  have code := canonical_code e
  have path := scalarStep (s := s) 236 (by decide) image h.pc h.running code
    targets.space targets.lookup targets.stream (by intro bad;exact False.elim ((by decide : (236 : Nat) ≠ 294) bad))
    (scalarStep (s := u) 240 (by decide) image rfl h.running code
      targets.space targets.lookup targets.stream (by intro bad; contradiction)
      (scalarStep (s := w) 243 (by decide) image rfl h.running code
      targets.space targets.lookup targets.stream (by intro bad;exact False.elim ((by decide : (243 : Nat) ≠ 294) bad))
      (scalarStep (s := v) 247 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro bad;exact False.elim ((by decide : (247 : Nat) ≠ 294) bad)) (.stop t))))
  have ptr : w.regs.rbp = frameRef a := h.refPtr
  refine ⟨t,by simpa only [paramTrace,observe,ptr,h.refPtr] using path,
    ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.refPtr,h.stack,h.ptr⟩,
    rfl,h.startValue,?_,?_⟩
  · change (s.mem.readSize .w (s.regs.rbp + 14) &&& 65535) + s.regs.rax = _
    rw [h.refPtr,h.toLive.length e,h.startValue,BitVec.add_comm,packet_stop]
  · change (s.mem.readSize .b (s.regs.rbp + 1) &&& 255) &&& 1 = _
    have byte : s.mem.readSize .b (s.regs.rbp + 1) =
        (s.mem.read (s.regs.rbp + 1)).setWidth 64 := by
      simp [Mem.readSize,Mem.readN,Size.bytes]
    rw [byte,h.refPtr,h.toLive.fin e,BitVec.and_assoc]
    exact packed_fin a

end Quic.RefLost.X86_64
