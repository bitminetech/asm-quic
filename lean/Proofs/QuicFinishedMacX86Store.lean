import Proofs.QuicFinishedMacX86Align
import Proofs.QuicFinishedMacX86Keep

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

structure ForCopy (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = copyPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1432
  dst : t.regs.r13 = s.regs.rsi
  fromAddr : t.regs.rsi = s.regs.rbp+616
  dest : t.regs.rdi = spot s 1552
  ptr : t.regs.rdx = spot s 1744
  size : t.mem.readSize .q (spot s 1744) = 32
  ret : t.mem.readSize .q (spot s 1432) = base+179
  data : Resident base s t.mem

def storeLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+146,8,[(.write,spot s 1744,8)]⟩,⟨base+154,4,[]⟩,
   ⟨base+158,8,[(.write,spot s 1752,8)]⟩,⟨base+166,8,[]⟩,
   ⟨base+174,5,[(.write,spot s 1440-8,8)]⟩]

theorem Aligned.push (h : Aligned base s t 146) (e : Entry os base s)
    (can : canonical (copyPC base) = true) :
    ∃ u, Path base t (storeLog base s) u ∧ ForCopy base s u := by
  have pc146 : t.rip = base+146 := h.pc
  have a : t.regs.rsp+304 = spot s 1744 := by rw [h.sp];exact plus _ 1440 304
  have b : t.regs.rsp+312 = spot s 1752 := by rw [h.sp];exact plus _ 1440 312
  have code := h.data.code e
  have d1 := stored t.mem s e t.regs.rdx (i:=1744) (by decide)
  rw [← a] at d1
  have r1 : Resident base s (op146 t).mem := h.data.keep e d1 (by decide) (by decide)
  have code1 := r1.code e
  have p146 := single146 (s:=t) code pc146 h.live
  let z154 := op146 t
  have pc154 : z154.rip = base+154 := by
    change t.rip+8 = _
    rw [pc146,BitVec.add_assoc];rfl
  have p154 := single154 (s:=z154) code1 pc154 h.live
  let z158 := op154 z154
  have pc158 : z158.rip = base+158 := by
    change z154.rip+4 = _
    rw [pc154,BitVec.add_assoc];rfl
  have p158 := single158 (s:=z158) code1 pc158 h.live
  let z166 := op158 z158
  have pc166 : z166.rip = base+166 := by
    change z158.rip+8 = _
    rw [pc158,BitVec.add_assoc];rfl
  have d2 := stored z158.mem s e z158.regs.rcx (i:=1752) (by decide)
  have b' : z158.regs.rsp+312 = spot s 1752 := b
  rw [← b'] at d2
  have r2 : Resident base s z166.mem := r1.keep e d2 (by decide) (by decide)
  have code2 := r2.code e
  have p166 := single166 (s:=z166) code2 pc166 h.live
  let z174 := op166 z166
  have pc174 : z174.rip = base+174 := by
    change z166.rip+8 = _
    rw [pc166,BitVec.add_assoc];rfl
  have q := call174 (s:=s) (t:=z174) code2 pc174 h.live h.sp can
  have d3 := stored z174.mem s e (base+179) (i:=1432) (by decide)
  rw [a] at p146
  rw [b'] at p158
  refine ⟨invoke s z174 (copyPC base) (base+179),p146.trans (p154.trans (p158.trans (p166.trans q))),
    rfl,h.live,h.df,rfl,h.dst,h.fromAddr,h.dest,a,?_,read_write_word _ _ _,
    r2.keep e d3 (by decide) (by decide)⟩
  exact (wordKept e d3 (k:=1744) (by decide) (by decide) (by decide)).trans
    ((wordKept e d2 (k:=1744) (by decide) (by decide) (by decide)).trans (by
      change (t.mem.writeSize .q (t.regs.rsp+304) t.regs.rdx).readSize .q (spot s 1744) = _
      rw [a,read_write_word,h.size]))

end Quic.FinishedMac.X86_64
