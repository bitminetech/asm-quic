import Proofs.QuicUnprotectGather
import Proofs.QuicInstallKeysX86Grants
import Proofs.QuicUnprotectX86Width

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

structure Pointed (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+221
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1624
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  width : t.regs.rax = size (pointers s) s.mem.read
  dst : t.regs.rdi = (pointers s).hp.sample
  count : t.regs.rsi = (pointers s).count
  mask : t.regs.rdx = (pointers s).hp.mask
  stable : Stable s t.mem
  masked : Masked (bottom s) 1736 (pointers s) s.mem.read t.mem.read

theorem keepSlot (e : Entry os base s) (h : Stable s m) (d : Delta (bottom s) i 8 m.read l.read)
    (fit : i+8 ≤ 1680) : Stable s l := by
  intro a ha
  refine (d _ ?_).trans (h _ ha)
  rw [within,index e.bound (show i < 1736 by omega),e.low]
  have := e.stackLower
  rcases ha with free|saved
  · have := free.1;unfold stackFree outside at this;omega
  · omega

theorem keepMask (e : Entry os base s) (h : Masked (bottom s) 1736 (pointers s) s.mem.read m.read)
    (d : Delta (bottom s) i 8 m.read l.read) (fit : i+8 ≤ 1736) :
    Masked (bottom s) 1736 (pointers s) s.mem.read l.read := by
  have same (a : Val) (off : ¬within (bottom s) 1736 a) := d a fun hit => off (subrange e.bound fit hit)
  constructor
  · intro j
    exact (same _ ((e.buffers.child (Nat.le_refl _)).mask.away j.isLt)).trans (h.bytes j)
  · intro a off free
    exact (same _ off).trans (h.frame _ off free)

def pointLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+188,5,[(.write,spot s 1648,8)]⟩,⟨base+193,5,[(.read,spot s 1632,8)]⟩,
   ⟨base+198,7,[]⟩,⟨base+205,4,[]⟩,⟨base+209,7,[]⟩,⟨base+216,5,[(.read,spot s 1648,8)]⟩]

attribute [local irreducible] Mem.readSize Mem.writeSize

structure SavedWidth (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+193
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1624
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  width : t.mem.readSize .q (spot s 1648) = size (pointers s) s.mem.read
  stable : Stable s t.mem
  masked : Masked (bottom s) 1736 (pointers s) s.mem.read t.mem.read

theorem saveWidth (e : Entry os base s) (h : Sized base s t) :
    ∃ u, Path base t [⟨base+188,5,[(.write,spot s 1648,8)]⟩] u ∧ SavedWidth base s u := by
  let v188 := t
  have c188 := h.pc
  have p188 := single188 (s:=v188) (h.stable.code e) c188 h.live
  let v193 := op188 v188
  have c193 : v193.rip = base+193 := by
    change v188.rip+5 = _
    rw [c188,BitVec.add_assoc];rfl
  have addr : t.regs.rsp+24 = spot s 1648 := by rw [h.sp];exact plus _ 1624 24
  have ptr : t.regs.rsp+8 = spot s 1632 := by rw [h.sp];exact plus _ 1624 8
  have mem : v193.mem = t.mem.writeSize .q (spot s 1648) t.regs.rax := by
    change t.mem.writeSize .q (t.regs.rsp+24) _ = _
    rw [addr]
  have d : Delta (bottom s) 1648 8 t.mem.read v193.mem.read := by
    rw [mem];exact stored _ _ e _ (by decide)
  have f := keepSlot e h.stable d (by decide)
  change Path _ _ [⟨base+188,5,[(.write,t.regs.rsp+24,8)]⟩] _ at p188
  rw [addr] at p188
  refine ⟨v193,p188,c193,h.live,h.df,h.sp,h.buf,h.pn,
    (wordKept (k:=1632) e d (by decide) (by decide) (by decide)).trans h.work,?_,f,
    keepMask e h.masked d (by decide)⟩
  rw [mem,read_write_word,h.width]

structure WorkReady (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+205
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1624
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  width : t.mem.readSize .q (spot s 1648) = size (pointers s) s.mem.read
  dst : t.regs.rdi = (pointers s).hp.sample
  ptr : t.regs.r11 = s.regs.r8
  stable : Stable s t.mem
  masked : Masked (bottom s) 1736 (pointers s) s.mem.read t.mem.read

def workLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+188,5,[(.write,spot s 1648,8)]⟩,⟨base+193,5,[(.read,spot s 1632,8)]⟩,
   ⟨base+198,7,[]⟩]

theorem workPath (e : Entry os base s) (before : Sized base s t) :
    ∃ u, Path base t (workLog base s) u ∧ WorkReady base s u := by
  obtain ⟨v193,p188,h⟩ := saveWidth e before
  have c193 := h.pc
  have addr : v193.regs.rsp+24 = spot s 1648 := by rw [h.sp];exact plus _ 1624 24
  have ptr : v193.regs.rsp+8 = spot s 1632 := by rw [h.sp];exact plus _ 1624 8
  have code := h.stable.code e
  have p193 := single193 (s:=v193) code c193 h.live
  let v198 := op193 v193
  have c198 : v198.rip = base+198 := by
    change v193.rip+5 = _
    rw [c193,BitVec.add_assoc];rfl
  have p198 := single198 (s:=v198) code c198 h.live
  let v205 := op198 v198
  have c205 : v205.rip = base+205 := by
    change v198.rip+7 = _
    rw [c198,BitVec.add_assoc];rfl
  rw [ptr] at p193
  have work : v198.regs.r11 = s.regs.r8 := by
    change v193.mem.readSize .q (v193.regs.rsp+8) = _
    rw [ptr,h.work]
  refine ⟨v205,p188.trans (p193.trans p198),c205,h.live,h.df,h.sp,h.buf,h.pn,h.work,h.width,?_,work,h.stable,h.masked⟩
  change v198.regs.r11+3368 = _
  rw [work];rfl

theorem pointPath (e : Entry os base s) (before : Sized base s t) :
    ∃ u, Path base t (pointLog base s) u ∧ Pointed base s u := by
  obtain ⟨v205,p188,h⟩ := workPath e before
  have c205 := h.pc
  have addr : v205.regs.rsp+24 = spot s 1648 := by rw [h.sp];exact plus _ 1624 24
  have code := h.stable.code e
  have p205 := single205 (s:=v205) code c205 h.live
  let v209 := op205 v205
  have c209 : v209.rip = base+209 := by
    change v205.rip+4 = _
    rw [c205,BitVec.add_assoc];rfl
  have p209 := single209 (s:=v209) code c209 h.live
  let v216 := op209 v209
  have c216 : v216.rip = base+216 := by
    change v209.rip+7 = _
    rw [c209,BitVec.add_assoc];rfl
  have p216 := single216 (s:=v216) code c216 h.live
  let v221 := op216 v216
  have c221 : v221.rip = base+221 := by
    change v216.rip+5 = _
    rw [c216,BitVec.add_assoc];rfl
  change Path _ _ [⟨base+216,5,[(.read,v205.regs.rsp+24,8)]⟩] _ at p216
  rw [addr] at p216
  refine ⟨v221,p188.trans (p205.trans (p209.trans p216)),c221,h.live,h.df,h.sp,h.buf,h.pn,h.work,?_,h.dst,?_,?_,h.stable,h.masked⟩
  · change v205.mem.readSize .q (v205.regs.rsp+24) = _
    rw [addr,h.width]
  · change v205.regs.rdi+8 = _
    rw [h.dst];rfl
  · change v205.regs.r11+3384 = _
    rw [h.ptr];rfl

end Quic.Unprotect.X86_64
