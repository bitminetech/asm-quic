import Proofs.QuicUnprotectX86Copied
import Proofs.QuicCopyX86_64

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



structure ForCopy (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = copyPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1616
  key : t.regs.rbx = s.regs.rdi
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  fixed : Fixed s t.mem
  dst : t.regs.rdi = (pointers s).hp.sample
  src : t.regs.rsi = (pointers s).source
  ptr : t.regs.rdx = spot s 1656
  count : t.mem.readSize .q (spot s 1656) = 16
  ret : t.mem.readSize .q (spot s 1616) = base+115

def copyLog (base : Val) (s : Cpu) :=
  Quic.Copy.X86_64.expectedTrace (copyPC base) (pointers s).hp.sample (pointers s).source
    (spot s 1656) (spot s 1616) 16

theorem ForCopy.run (h : ForCopy base s t) (e : Entry os base s) (r : CopyCode base s)
    (fit : (pointers s).fits) (aligned : (pointers s).source.toNat % 8 = 0) :
    ∃ u, Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s) t u ∧
      u.rip = base+115 ∧ Retained s u := by
  have al := e.stackAligned
  have low := e.stackLower
  have b := e.buffers.dst
  have ent : ∃ entry : Quic.Copy.X86_64.Entry (copyPC base) t, entry.count = 16 := by
    refine ⟨⟨h.pc,h.live,h.df,?_,16,?_,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
    · intro i hi
      exact (h.fixed.same e (e.off.mp (r.separate i hi).1)).trans (r.loaded i hi)
    · rw [h.ptr,h.count];rfl
    · rw [h.src];exact (e.buffers.source fit).bound
    · rw [h.dst];exact b.bound
    · rw [h.dst,h.src];exact e.buffers.separate fit
    · rw [h.dst]
      intro a hit i hi eq
      subst a
      exact (r.separate i hi).2 (e.buffers.touch (Nat.le_refl _) hit)
    · rw [h.dst,h.sp]
      intro a hit i hi eq
      apply b.apart a hit
      subst a
      change within _ _ (atByte (spot s 1616) i)
      rw [spot,plus];exact e.absolute (by omega)
    · rw [h.dst,h.ptr]
      intro a hit i hi eq
      apply b.apart a hit
      subst a
      change within _ _ (atByte (spot s 1656) i)
      rw [spot,plus];exact e.absolute (by omega)
    · rw [h.sp,e.slot (by decide)];omega
    · rw [h.dst,h.src,h.ptr]
      exact ⟨(e.buffers.child (Nat.le_refl _)).sampleAligned,aligned,by rw [e.slot (by decide)];omega⟩
    · rw [h.sp,h.ret];exact e.codeValid 115 (by decide)
  obtain ⟨entry,eq⟩ := ent
  obtain ⟨u,run,rip,live,regs,same,data⟩ := Quic.Copy.X86_64.call _ _ entry
  rw [h.dst,h.src,h.ptr,h.sp,eq] at run
  rw [h.sp,h.ret] at rip
  rw [h.dst,h.src,eq] at data
  obtain ⟨stable,work⟩ := Fixed.after e h.fixed data (by decide)
  refine ⟨u,run,rip,live,(congrArg (fun z => z.1.df) same).trans h.df,?_,?_,?_,?_,
    work.trans h.work,stable,e.buffers.transfer fit (fun _ off => h.fixed.same e off) data⟩
  · rw [regs]
    change t.regs.rsp+8 = _
    rw [h.sp];exact plus _ 1616 8
  · rw [regs];exact h.key
  · rw [regs];exact h.buf
  · rw [regs];exact h.pn

end Quic.Unprotect.X86_64
