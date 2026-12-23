import Proofs.QuicUnprotectX86Mask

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


open Quic.InstallKeys.X86_64 (wordRead)

open Quic.CrxTouches.Registered (read64)
open Quic.MaskHeader.X86_64 (fixedTrace)

open Quic.MaskHeader.X86_64 (argument)

structure Unmasked (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+247
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1624
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  stable : Stable s t.mem
  data : Scattering (bottom s) 1736 (pointers s) s.mem.read t.mem.read 0

theorem afterMask (e : Entry os base s) (g : MaskCode base s) (h : Filling base s t 242 4) :
    ∃ a u, Path base t (maskCallLog base s) a ∧
      Quic.MaskHeader.X86_64.Entry (maskPC base) a (maskRead s) (maskWrite s) (maskExec base) ∧
      Quic.MaskHeader.X86_64.Fetched (maskPC base) a (fixedTrace (maskPC base) a) u ∧
      Calling base s a ∧ Unmasked base s u := by
  obtain ⟨a,path,r⟩ := maskCall e g h
  have entry := bindMask e g r
  obtain ⟨u,exec,mem,_,sp,pc,live,nv,amb⟩ := Quic.MaskHeader.X86_64.equal.1 _ _ _ _ _ entry
  have out : u.mem = a.mem.writeSize .q (pointers s).hp.sample
      (Quic.MaskHeader.referenceWord (a.mem.readSize .q (pointers s).hp.sample)
        (a.mem.readSize .q (pointers s).count) (a.mem.readSize .q (pointers s).hp.mask)) := by
    rw [mem]
    unfold Quic.MaskHeader.X86_64.resultMemory Quic.MaskHeader.X86_64.readArgument
    rw [r.dst,r.count,r.mask]
  have same : ∀ b, ¬within (pointers s).hp.sample 8 b → u.mem.read b = a.mem.read b := by
    rw [out];exact wordOther _ _ e.buffers.headBound
  have keep : ∀ b, ¬writable (pointers s) b → u.mem.read b = a.mem.read b :=
    fun b off => same b fun hit => off (e.buffers.touch (by decide) hit)
  refine ⟨a,u,path,entry,exec,r,?_,live,(congrArg (fun z => z.2.2.2.2.2) amb).trans r.df,?_,
    (congrArg (fun z => z.2.1) nv).trans r.buf,(congrArg (fun z => z.2.2.1) nv).trans r.pn,
    (workPacket e keep).trans r.work,stablePacket r.stable e keep,r.data.returned ?_ same⟩
  · rw [pc,r.sp,r.ret]
  · rw [sp,r.sp];exact plus _ 1616 8
  · rw [←wordRead,out,read_write_word,wordRead,wordRead,wordRead]

#print axioms afterMask
end Quic.Unprotect.X86_64
