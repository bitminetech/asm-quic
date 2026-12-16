import Proofs.QuicDetectLossX86Bytes
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


structure Spills (p : Buffers) (s : Cpu) (m : Mem) : Prop where
  savedrbx : m.readSize .q (slot p 160) = s.regs.rbx
  savedrbp : m.readSize .q (slot p 152) = s.regs.rbp
  savedr12 : m.readSize .q (slot p 144) = s.regs.r12
  savedr13 : m.readSize .q (slot p 136) = s.regs.r13
  savedr14 : m.readSize .q (slot p 128) = s.regs.r14
  savedr15 : m.readSize .q (slot p 120) = s.regs.r15
  link : m.readSize .q (slot p 168) = p.ret

def save (p : Buffers) (s : Cpu) (m : Mem) :=
  let m1 := m.writeSize .q (slot p 160) s.regs.rbx
  let m2 := m1.writeSize .q (slot p 152) s.regs.rbp
  let m3 := m2.writeSize .q (slot p 144) s.regs.r12
  let m4 := m3.writeSize .q (slot p 136) s.regs.r13
  let m5 := m4.writeSize .q (slot p 128) s.regs.r14
  let m6 := m5.writeSize .q (slot p 120) s.regs.r15
  m6

theorem saved (g : Geometry os.profile p) (s : Cpu) (m : Mem)
    (ret : m.readSize .q p.sp = p.ret) :
    Spills p s (save p s m) ∧
    MemoryFrame (p.stackWrite os.profile).Contains m (save p s m) := by
  let m1 := m.writeSize .q (slot p 160) s.regs.rbx
  let m2 := m1.writeSize .q (slot p 152) s.regs.rbp
  let m3 := m2.writeSize .q (slot p 144) s.regs.r12
  let m4 := m3.writeSize .q (slot p 136) s.regs.r13
  let m5 := m4.writeSize .q (slot p 128) s.regs.r14
  let m6 := m5.writeSize .q (slot p 120) s.regs.r15
  constructor
  · constructor
    · exact (stack_keep g m5 160 120 (by decide) (by decide) (by decide) s.regs.r15).trans
        ((stack_keep g m4 160 128 (by decide) (by decide) (by decide) s.regs.r14).trans
        ((stack_keep g m3 160 136 (by decide) (by decide) (by decide) s.regs.r13).trans
        ((stack_keep g m2 160 144 (by decide) (by decide) (by decide) s.regs.r12).trans
        ((stack_keep g m1 160 152 (by decide) (by decide) (by decide) s.regs.rbp).trans
        (stack_written g m 160 (by decide) s.regs.rbx)))))
    · exact (stack_keep g m5 152 120 (by decide) (by decide) (by decide) s.regs.r15).trans
        ((stack_keep g m4 152 128 (by decide) (by decide) (by decide) s.regs.r14).trans
        ((stack_keep g m3 152 136 (by decide) (by decide) (by decide) s.regs.r13).trans
        ((stack_keep g m2 152 144 (by decide) (by decide) (by decide) s.regs.r12).trans
        (stack_written g m1 152 (by decide) s.regs.rbp))))
    · exact (stack_keep g m5 144 120 (by decide) (by decide) (by decide) s.regs.r15).trans
        ((stack_keep g m4 144 128 (by decide) (by decide) (by decide) s.regs.r14).trans
        ((stack_keep g m3 144 136 (by decide) (by decide) (by decide) s.regs.r13).trans
        (stack_written g m2 144 (by decide) s.regs.r12)))
    · exact (stack_keep g m5 136 120 (by decide) (by decide) (by decide) s.regs.r15).trans
        ((stack_keep g m4 136 128 (by decide) (by decide) (by decide) s.regs.r14).trans
        (stack_written g m3 136 (by decide) s.regs.r13))
    · exact (stack_keep g m5 128 120 (by decide) (by decide) (by decide) s.regs.r15).trans
        (stack_written g m4 128 (by decide) s.regs.r14)
    · exact stack_written g m5 120 (by decide) s.regs.r15
    · have link : m.readSize .q (slot p 168) = p.ret := by
        rw [show slot p 168 = p.sp by unfold slot frame; bv_omega]; exact ret
      exact (stack_keep g m5 168 120 (by decide) (by decide) (by decide) s.regs.r15).trans
        ((stack_keep g m4 168 128 (by decide) (by decide) (by decide) s.regs.r14).trans
        ((stack_keep g m3 168 136 (by decide) (by decide) (by decide) s.regs.r13).trans
        ((stack_keep g m2 168 144 (by decide) (by decide) (by decide) s.regs.r12).trans
        ((stack_keep g m1 168 152 (by decide) (by decide) (by decide) s.regs.rbp).trans
        ((stack_keep g m 168 160 (by decide) (by decide) (by decide) s.regs.rbx).trans
        (link))))))
  · exact (stack_word g 160 (by decide) m s.regs.rbx).trans
      ((stack_word g 152 (by decide) m1 s.regs.rbp).trans
      ((stack_word g 144 (by decide) m2 s.regs.r12).trans
      ((stack_word g 136 (by decide) m3 s.regs.r13).trans
      ((stack_word g 128 (by decide) m4 s.regs.r14).trans
      (stack_word g 120 (by decide) m5 s.regs.r15)))))

structure Targets (p : Buffers) : Prop where
  space : canonical (p.entry + (-4688#64)) = true
  record : canonical (p.entry + (-2768#64)) = true
  retire : canonical (p.entry + (-2384#64)) = true
  congestion : canonical (p.entry + 832) = true
  persistent : canonical (p.entry + 2032) = true

theorem canonical_code (entry : Loaded l a) :
    ∀ off ∈ x86Sites, canonical (addr (buffers a).entry off) = true := by
  have fit : ∀ i ∈ x86Sites, i < 709 := by decide +kernel
  intro off site
  apply (entry.codeExecutable _ ?_).2
  apply address_inside _ entry.geometry.codeValid
  change off < ((buffers a).code os.profile).size
  rw [code_size]
  exact fit off site

end Quic.DetectLoss.Machine.X86_64
