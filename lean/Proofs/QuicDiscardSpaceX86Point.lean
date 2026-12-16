import Proofs.QuicDiscardSpaceX86Flags
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


structure Pointed (a : Invocation os) (s : Cpu) (off : Nat) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry (off)
  base : s.regs.r15 = (buffers a).state
  request : s.regs.rbp = ((buffers a).request)
  connPtr : s.regs.rbx = (connection a)
  view : View (buffers a) (arena a s) (arena a a.initial)
  ptr : s.regs.r12 = pn a
  success : s.regs.rax = 0

def pointTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 40,5,[(.read,frame p + 32,8)]⟩,⟨addr p.entry 45,3,[]⟩]

theorem point_run (e : Loaded l a) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry (pointTrace (buffers a)) s t ∧ Pointed a t 48 := by
  let p := buffers a

  let u := scalar p.entry s 40
  let t := scalar p.entry u 45
  have image := h.image e
  have code := canonical_code e
  have path := scalarStep (s := s) 40 (by decide) image h.pc h.running code
      (fun bad => False.elim ((by decide : 40 ≠ 257) bad)) (scalarStep (s := u) 45 (by decide) image rfl h.running code
      (fun bad => False.elim ((by decide : 45 ≠ 257) bad)) (.stop t))
  have rd : s.mem.readSize .q (frame p + 32) = spaceResult a := h.result
  refine ⟨t,?_,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,
    h.base,h.request,h.connPtr,h.view,?_,h.success⟩
  · simpa only [pointTrace,observe,h.sp] using path
  · change s.mem.readSize .q (s.regs.rsp+32) + s.regs.rbx = _
    rw [h.sp,rd,h.connPtr,BitVec.add_comm];rfl

end Quic.DiscardSpace.Machine.X86_64
