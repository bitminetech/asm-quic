import Expected.QuicUnprotectX86Return
import Proofs.QuicUnprotectX86After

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

structure Sending (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+267
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1624
  buf : t.regs.rbp = s.regs.rsi
  work : t.regs.r11 = s.regs.r8
  stable : Stable s t.mem
  data : Scattering (bottom s) 1736 (pointers s) s.mem.read t.mem.read 4

def sendStart (base : Val) (s : Cpu) : List Event :=
  [⟨base+247,5,[(.read,spot s 1632,8)]⟩,⟨base+252,3,[]⟩,
   ⟨base+255,7,[(.read,atByte (pointers s).hp.sample 1,4)]⟩,
   ⟨base+262,5,[(.write,(pointers s).window,4)]⟩]

theorem beginSend (e : Entry os base s) (fit : (pointers s).fits) (h : Unmasked base s t) :
    ∃ u, Path base t (sendStart base s) u ∧ Sending base s u := by
  let v247 := t
  have c247 := h.pc
  have code := h.stable.code e
  have p247 := single247 (s:=v247) code c247 h.live
  let v252 := op247 v247
  have c252 : v252.rip = base+252 := by
    change v247.rip+5 = _
    rw [c247,BitVec.add_assoc];rfl
  have p252 := single252 (s:=v252) code c252 h.live
  let v255 := op252 v252
  have c255 : v255.rip = base+255 := by
    change v252.rip+3 = _
    rw [c252,BitVec.add_assoc];rfl
  have p255 := single255 (s:=v255) code c255 h.live
  let v262 := op255 v255
  have c262 : v262.rip = base+262 := by
    change v255.rip+7 = _
    rw [c255,BitVec.add_assoc];rfl
  have p262 := single262 (s:=v262) code c262 h.live
  let v267 := op262 v262
  have c267 : v267.rip = base+267 := by
    change v262.rip+5 = _
    rw [c262,BitVec.add_assoc];rfl
  have ptr : t.regs.rsp+8 = spot s 1632 := by rw [h.sp];exact plus _ 1624 8
  have work : v252.regs.r11 = s.regs.r8 := by
    change t.mem.readSize .q (t.regs.rsp+8) = _
    rw [ptr,h.work]
  have srcAddr : v252.regs.r11+3369 = atByte (pointers s).hp.sample 1 := by
    rw [work]
    change s.regs.r8+3369 = s.regs.r8+3368+1
    rw [BitVec.add_assoc];rfl
  have dstAddr : t.regs.rbp+t.regs.r12 = (pointers s).window := by rw [h.buf,h.pn];rfl
  change Path _ _ [⟨base+255,7,[(.read,v252.regs.r11+3369,4)]⟩] _ at p255
  change Path _ _ [⟨base+262,5,[(.write,t.regs.rbp+t.regs.r12,4)]⟩] _ at p262
  rw [ptr] at p247
  rw [srcAddr] at p255
  rw [dstAddr] at p262
  have mem : v267.mem = moveFour t.mem (atByte (pointers s).hp.sample 1) (pointers s).window := by
    change moveFour t.mem (v252.regs.r11+3369) (t.regs.rbp+t.regs.r12) = _
    rw [srcAddr,dstAddr]
  have same : ∀ a, ¬within (pointers s).window 4 a → v267.mem.read a = t.mem.read a := by
    rw [mem]
    intro a off
    apply otherFour
    intro i hi eq
    subst a
    exact off (inside (e.buffers.window fit).bound hi)
  have keep : ∀ a, ¬writable (pointers s) a → v267.mem.read a = t.mem.read a :=
    fun a off => same _ fun hit => off (.inl (e.buffers.inPacket fit hit))
  refine ⟨v267,p247.trans (p252.trans (p255.trans p262)),c267,h.live,h.df,h.sp,h.buf,work,
    stablePacket h.stable e keep,h.data.advance e.buffers fit ?_ same (by decide)⟩
  intro i hi
  rw [mem,copiedFour _ _ _ i hi,plus]

end Quic.Unprotect.X86_64
