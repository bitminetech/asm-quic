import Proofs.QuicUnprotectX86Bind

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



open Crypto.Baseline (Authority)
variable {auth : Authority}


structure Resumed (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+163
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1624
  zero : t.regs.rax = 0
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  stable : Stable s t.mem
  masked : Masked (bottom s) 1736 (pointers s) s.mem.read t.mem.read

theorem ReadyHp.finish (h : ReadyHp base s t) (e : Entry os base s)
    {log} (run : Quic.HpCore.X86_64.RunTo os (childPC base) t u auth log) :
    Resumed base s u := by
  obtain ⟨_,live,pc,sp,nv,df,zero,post⟩ := run
  rw [h.low,h.args] at post
  have safe (a : Val) (inSlot : within (bottom s) 1736 a)
      (high : (bottom s).toNat+1624 ≤ a.toNat) : u.mem.read a = t.mem.read a :=
    post.2 _ (by unfold within;omega)
      (fun hit => (e.buffers.child (Nat.le_refl _)).mask.apart _ hit inSlot)
  have frame : Stable s u.mem := by
    intro a ha
    refine Eq.trans ?_ (h.stable _ ha)
    rcases ha with f|saved
    · exact post.2 _ (by have := e.off.mp f.1;unfold within at *;omega)
        (fun hit => f.2 (e.buffers.maskTouch hit))
    · have := e.stackLower
      apply safe
      · rw [within,e.low];omega
      · rw [e.low];omega
  refine ⟨pc.trans h.retPC,live,df,?_,zero,?_,?_,?_,frame,
    h.copied.masked e.buffers (by decide) post⟩
  · rw [sp,h.sp];exact plus _ 1616 8
  · exact (congrArg (fun z => z.2.1) nv).trans h.buf
  · exact (congrArg (fun z => z.2.2.1) nv).trans h.pn
  · refine Eq.trans ?_ h.work
    apply read_word_unchanged
    intro i hi
    change u.mem.read (atByte (atByte (bottom s) 1632) i) =
      t.mem.read (atByte (atByte (bottom s) 1632) i)
    rw [plus]
    have fit : 1632+i < 1736 := by omega
    apply safe _ (e.absolute fit)
    rw [index e.bound fit];omega

theorem ReadyHp.visible {x y : Cpu} (h : ReadyHp base s t) (g : ReadyHp base x y) (same : Public s x) :
    Quic.HpCore.X86_64.Public t y := by
  simp only [Quic.HpCore.X86_64.Public,h.sp,g.sp,h.key,g.key,h.sample,g.sample,h.mask,g.mask,
    h.retPC,g.retPC,spot,bottom,same.1,same.2.1,and_self]

#print axioms ReadyHp.finish
end Quic.Unprotect.X86_64
