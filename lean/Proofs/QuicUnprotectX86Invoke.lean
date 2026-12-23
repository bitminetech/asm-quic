import Proofs.QuicUnprotectX86Copy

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



def setupLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+91,5,[(.write,spot s 1656,8)]⟩,⟨base+96,4,[]⟩,
   ⟨base+100,5,[(.write,spot s 1664,8)]⟩,⟨base+105,5,[]⟩,
   ⟨base+110,5,[(.write,spot s 1624-8,8)]⟩]

theorem setup (e : Entry os base s) (h : Ready base s t) (r : CopyCode base s)
    (aligned : (pointers s).source.toNat % 8 = 0) :
    ∃ u, Path base t (setupLog base s) u ∧ ForCopy base s u := by
  let v91 := t
  have c91 := h.pc
  rw [if_pos aligned] at c91
  have addr : t.regs.rsp+32 = spot s 1656 := by rw [h.sp];exact plus _ 1624 32
  have more : t.regs.rsp+40 = spot s 1664 := by rw [h.sp];exact plus _ 1624 40
  have p91 := single91 (s:=v91) (h.fixed.code e) c91 h.live
  let v96 := op91 v91
  have c96 : v96.rip = base+96 := by
    change v91.rip+5 = _
    rw [c91,BitVec.add_assoc];rfl
  have m1 : v96.mem = t.mem.writeSize .q (spot s 1656) 16 := by
    change t.mem.writeSize .q (t.regs.rsp+32) t.regs.rdx = _
    rw [addr,h.len]
  have f1 : Fixed s v96.mem := by rw [m1]; exact h.fixed.write e _ (by decide)
  have p96 := single96 (s:=v96) (f1.code e) c96 h.live
  let v100 := op96 v96
  have c100 : v100.rip = base+100 := by
    change v96.rip+4 = _
    rw [c96,BitVec.add_assoc];rfl
  have p100 := single100 (s:=v100) (f1.code e) c100 h.live
  let v105 := op100 v100
  have c105 : v105.rip = base+105 := by
    change v100.rip+5 = _
    rw [c100,BitVec.add_assoc];rfl
  have m2 : v105.mem = v96.mem.writeSize .q (spot s 1664) v100.regs.rcx := by
    change v96.mem.writeSize .q (t.regs.rsp+40) _ = _
    rw [more]
  have f2 : Fixed s v105.mem := by rw [m2];exact f1.write e _ (by decide)
  have p105 := single105 (s:=v105) (f2.code e) c105 h.live
  let v110 := op105 v105
  have c110 : v110.rip = base+110 := by
    change v105.rip+5 = _
    rw [c105,BitVec.add_assoc];rfl
  have p110 := call110 (t:=v110) (f2.code e) c110 h.live h.sp r.target
  change Path base t [⟨base+91,5,[(.write,t.regs.rsp+32,8)]⟩] _ at p91
  change Path base v100 [⟨base+100,5,[(.write,t.regs.rsp+40,8)]⟩] _ at p100
  rw [addr] at p91
  rw [more] at p100
  let u := invoke s v110 (copyPC base) (base+115)
  have d1 : Delta (bottom s) 1656 8 t.mem.read v96.mem.read := by
    rw [m1];exact stored _ _ e _ (by decide)
  have d2 : Delta (bottom s) 1664 8 v96.mem.read v105.mem.read := by
    rw [m2];exact stored _ _ e _ (by decide)
  have d3 : Delta (bottom s) 1616 8 v105.mem.read u.mem.read :=
    stored v105.mem s e (base+115) (by decide)
  refine ⟨u,(p91.trans (p96.trans (p100.trans (p105.trans p110)))),rfl,h.live,h.df,rfl,h.key,h.buf,h.pn,?_,
    f2.next e d3 (by decide),h.dst,h.src,addr,?_,read_write_word _ _ _⟩
  · rw [wordKept e d3 (by decide) (by decide) (by decide),
        wordKept e d2 (by decide) (by decide) (by decide),
        wordKept e d1 (by decide) (by decide) (by decide),h.work]
  · rw [wordKept e d3 (by decide) (by decide) (by decide),
        wordKept e d2 (by decide) (by decide) (by decide),m1,read_write_word]

def resumeLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+115,5,[(.read,spot s 1656,8)]⟩,
   ⟨base+120,5,[(.read,spot s 1664,8)]⟩,⟨base+125,2,[]⟩]

theorem resume (e : Entry os base s) (h : Retained s t) (pc : t.rip = base+115) :
    ∃ u, Path base t (resumeLog base s) u ∧ u.rip = base+135 ∧ Retained s u := by
  let v115 := t
  have c115 := pc
  have code := h.stable.code e
  have p115 := single115 (s:=v115) code c115 h.live
  let v120 := op115 v115
  have c120 : v120.rip = base+120 := by
    change v115.rip+5 = _
    rw [c115,BitVec.add_assoc];rfl
  have p120 := single120 (s:=v120) code c120 h.live
  let v125 := op120 v120
  have c125 : v125.rip = base+125 := by
    change v120.rip+5 = _
    rw [c120,BitVec.add_assoc];rfl
  have p125 := single125 (s:=v125) code c125 h.live
  have addr : t.regs.rsp+32 = spot s 1656 := by rw [h.sp];exact plus _ 1624 32
  have more : t.regs.rsp+40 = spot s 1664 := by rw [h.sp];exact plus _ 1624 40
  change Path base t [⟨base+115,5,[(.read,t.regs.rsp+32,8)]⟩] _ at p115
  change Path base v120 [⟨base+120,5,[(.read,t.regs.rsp+40,8)]⟩] _ at p120
  rw [addr] at p115
  rw [more] at p120
  rw [op125,c125,BitVec.add_assoc,BitVec.add_assoc] at p125
  change Path base v125 _ (v125.setRipChecked (base+135)) at p125
  have can : canonical (base+135) = true := e.codeValid 135 (by decide)
  simp only [Cpu.setRipChecked,can,if_true] at p125
  exact ⟨_,p115.trans (p120.trans p125),rfl,h.live,h.df,h.sp,h.key,h.buf,h.pn,h.work,h.stable,h.copied⟩

end Quic.Unprotect.X86_64
