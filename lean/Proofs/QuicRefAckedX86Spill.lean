import Proofs.QuicRefAckedX86Bytes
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


structure Spills (p : Buffers) (s : Cpu) (m : Mem) : Prop where
  savedrbx : m.readSize .q (slot p 48) = s.regs.rbx
  savedrbp : m.readSize .q (slot p 40) = s.regs.rbp
  link : m.readSize .q (slot p 56) = p.ret

def save (p : Buffers) (s : Cpu) (m : Mem) :=
  let m1 := m.writeSize .q (slot p 48) s.regs.rbx
  let m2 := m1.writeSize .q (slot p 40) s.regs.rbp
  m2

theorem saved (g : Geometry os.profile p) (s : Cpu) (m : Mem)
    (ret : m.readSize .q p.sp = p.ret) :
    Spills p s (save p s m) ∧
    MemoryFrame (p.stackWrite os.profile).Contains m (save p s m) := by
  let m1 := m.writeSize .q (slot p 48) s.regs.rbx
  let m2 := m1.writeSize .q (slot p 40) s.regs.rbp
  constructor
  · constructor
    · exact (stack_keep g m1 48 40 (by decide) (by decide) (by decide) s.regs.rbp).trans
        (stack_written g m 48 (by decide) s.regs.rbx)
    · exact stack_written g m1 40 (by decide) s.regs.rbp
    · have link : m.readSize .q (slot p 56) = p.ret := by
        rw [show slot p 56 = p.sp by unfold slot frame; bv_omega]; exact ret
      exact (stack_keep g m1 56 40 (by decide) (by decide) (by decide) s.regs.rbp).trans
        ((stack_keep g m 56 48 (by decide) (by decide) (by decide) s.regs.rbx).trans link)
  · exact (stack_word g 48 (by decide) m s.regs.rbx).trans
      (stack_word g 40 (by decide) m1 s.regs.rbp)

structure Targets (p : Buffers) : Prop where
  lookup : canonical (p.entry + 528) = true
  stream : canonical (p.entry + 5600) = true
  reset : canonical (p.entry + 6160) = true

theorem canonical_code (entry : Loaded l a) :
    ∀ off ∈ x86Sites, canonical (addr (buffers a).entry off) = true := by
  have fit : ∀ i ∈ x86Sites, i < 124 := by decide +kernel
  intro off site
  apply (entry.codeExecutable _ ?_).2
  apply address_inside _ entry.geometry.codeValid
  change off < ((buffers a).code os.profile).size
  rw [code_size]
  exact fit off site

end Quic.RefAcked.X86_64
