import Proofs.QuicRecordGoneX86Bytes
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


structure Spills (p : Buffers) (s : Cpu) (m : Mem) : Prop where
  savedrbx : m.readSize .q (slot p 112) = s.regs.rbx
  savedrbp : m.readSize .q (slot p 104) = s.regs.rbp
  savedr12 : m.readSize .q (slot p 96) = s.regs.r12
  savedr13 : m.readSize .q (slot p 88) = s.regs.r13
  savedr14 : m.readSize .q (slot p 80) = s.regs.r14
  savedr15 : m.readSize .q (slot p 72) = s.regs.r15
  link : m.readSize .q (slot p 120) = p.ret

def save (p : Buffers) (s : Cpu) (m : Mem) :=
  let m1 := m.writeSize .q (slot p 112) s.regs.rbx
  let m2 := m1.writeSize .q (slot p 104) s.regs.rbp
  let m3 := m2.writeSize .q (slot p 96) s.regs.r12
  let m4 := m3.writeSize .q (slot p 88) s.regs.r13
  let m5 := m4.writeSize .q (slot p 80) s.regs.r14
  let m6 := m5.writeSize .q (slot p 72) s.regs.r15
  m6

theorem saved (g : Geometry os.profile p) (s : Cpu) (m : Mem)
    (ret : m.readSize .q p.sp = p.ret) :
    Spills p s (save p s m) ∧
    MemoryFrame (p.stackWrite os.profile).Contains m (save p s m) := by
  let m1 := m.writeSize .q (slot p 112) s.regs.rbx
  let m2 := m1.writeSize .q (slot p 104) s.regs.rbp
  let m3 := m2.writeSize .q (slot p 96) s.regs.r12
  let m4 := m3.writeSize .q (slot p 88) s.regs.r13
  let m5 := m4.writeSize .q (slot p 80) s.regs.r14
  let m6 := m5.writeSize .q (slot p 72) s.regs.r15
  constructor
  · constructor
    · exact (stack_keep g m5 112 72 (by decide) (by decide) (by decide) s.regs.r15).trans
        ((stack_keep g m4 112 80 (by decide) (by decide) (by decide) s.regs.r14).trans
        ((stack_keep g m3 112 88 (by decide) (by decide) (by decide) s.regs.r13).trans
        ((stack_keep g m2 112 96 (by decide) (by decide) (by decide) s.regs.r12).trans
        ((stack_keep g m1 112 104 (by decide) (by decide) (by decide) s.regs.rbp).trans
        (stack_written g m 112 (by decide) s.regs.rbx)))))
    · exact (stack_keep g m5 104 72 (by decide) (by decide) (by decide) s.regs.r15).trans
        ((stack_keep g m4 104 80 (by decide) (by decide) (by decide) s.regs.r14).trans
        ((stack_keep g m3 104 88 (by decide) (by decide) (by decide) s.regs.r13).trans
        ((stack_keep g m2 104 96 (by decide) (by decide) (by decide) s.regs.r12).trans
        (stack_written g m1 104 (by decide) s.regs.rbp))))
    · exact (stack_keep g m5 96 72 (by decide) (by decide) (by decide) s.regs.r15).trans
        ((stack_keep g m4 96 80 (by decide) (by decide) (by decide) s.regs.r14).trans
        ((stack_keep g m3 96 88 (by decide) (by decide) (by decide) s.regs.r13).trans
        (stack_written g m2 96 (by decide) s.regs.r12)))
    · exact (stack_keep g m5 88 72 (by decide) (by decide) (by decide) s.regs.r15).trans
        ((stack_keep g m4 88 80 (by decide) (by decide) (by decide) s.regs.r14).trans
        (stack_written g m3 88 (by decide) s.regs.r13))
    · exact (stack_keep g m5 80 72 (by decide) (by decide) (by decide) s.regs.r15).trans
        (stack_written g m4 80 (by decide) s.regs.r14)
    · exact stack_written g m5 72 (by decide) s.regs.r15
    · have link : m.readSize .q (slot p 120) = p.ret := by
        rw [show slot p 120 = p.sp by unfold slot frame; bv_omega]; exact ret
      exact (stack_keep g m5 120 72 (by decide) (by decide) (by decide) s.regs.r15).trans
        ((stack_keep g m4 120 80 (by decide) (by decide) (by decide) s.regs.r14).trans
        ((stack_keep g m3 120 88 (by decide) (by decide) (by decide) s.regs.r13).trans
        ((stack_keep g m2 120 96 (by decide) (by decide) (by decide) s.regs.r12).trans
        ((stack_keep g m1 120 104 (by decide) (by decide) (by decide) s.regs.rbp).trans
        ((stack_keep g m 120 112 (by decide) (by decide) (by decide) s.regs.rbx).trans
        (link))))))
  · exact (stack_word g 112 (by decide) m s.regs.rbx).trans
      ((stack_word g 104 (by decide) m1 s.regs.rbp).trans
      ((stack_word g 96 (by decide) m2 s.regs.r12).trans
      ((stack_word g 88 (by decide) m3 s.regs.r13).trans
      ((stack_word g 80 (by decide) m4 s.regs.r14).trans
      (stack_word g 72 (by decide) m5 s.regs.r15)))))

structure Targets (p : Buffers) : Prop where
  space : canonical (p.entry + (-2304#64)) = true
  ack : canonical (p.entry + 608) = true
  loss : canonical (p.entry + 784) = true

theorem canonical_code (entry : Loaded l a) :
    ∀ off ∈ x86Sites, canonical (addr (buffers a).entry off) = true := by
  have fit : ∀ i ∈ x86Sites, i < 263 := by decide +kernel
  intro off site
  apply (entry.codeExecutable _ ?_).2
  apply address_inside _ entry.geometry.codeValid
  change off < ((buffers a).code os.profile).size
  rw [code_size]
  exact fit off site

end Quic.RecordGone.X86_64
