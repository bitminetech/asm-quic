import Proofs.QuicExpandLabelX86Move

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def invoke (s t : Cpu) (target ret : Val) : Cpu :=
  {t with regs := {t.regs with rsp := spot s 856}, rip := target, mem := t.mem.writeSize .q (spot s 856) ret}

theorem invokeMem (s t : Cpu) (target ret : Val) :
    (invoke s t target ret).mem = t.mem.writeSize .q (spot s 856) ret := rfl

theorem invokeStep (target ret : Val) (disp : Val) (live : t.ms = none)
    (stack : t.regs.rsp = spot s 864) (resume : t.rip+5#64 = ret)
    (addr : ret+disp = target) (can : canonical target = true) :
    step ⟨.call (.rel disp),5⟩ t = invoke s t target ret := by
  have st : t.regs.rsp - BitVec.ofNat 64 Size.q.bytes = spot s 856 := by
    change t.regs.rsp - 8 = _
    rw [stack];unfold spot atByte;rw [BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  rw [call_effect t _ live (by rw [resume,addr];exact can),resume,addr]
  simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
  rw [st]
  rfl

theorem call202 (e : Entry os base s) (h : Fixed s t.mem) (pc : t.rip = base+202)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 864) :
    Path base t [⟨base+202,5,[(.write,spot s 864-8,8)]⟩]
      (invoke s t (copyPC base) (base+207)) := by
  have can : canonical (copyPC base) = true := by
    simpa [atByte] using (e.copySeparate 0 (by decide)).2
  have ret : t.rip+5#64 = base+207 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+207+(-2431) = copyPC base := by
    rw [BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=202) (h.code e) (by decide +kernel) pc live (dec202 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call289 (e : Entry os base s) (h : Fixed s t.mem) (pc : t.rip = base+289)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 864) :
    Path base t [⟨base+289,5,[(.write,spot s 864-8,8)]⟩]
      (invoke s t (copyPC base) (base+294)) := by
  have can : canonical (copyPC base) = true := by
    simpa [atByte] using (e.copySeparate 0 (by decide)).2
  have ret : t.rip+5#64 = base+294 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+294+(-2518) = copyPC base := by
    rw [BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=289) (h.code e) (by decide +kernel) pc live (dec289 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call481 (e : Entry os base s) (h : Fixed s t.mem) (pc : t.rip = base+481)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 864) :
    Path base t [⟨base+481,5,[(.write,spot s 864-8,8)]⟩]
      (invoke s t (copyPC base) (base+486)) := by
  have can : canonical (copyPC base) = true := by
    simpa [atByte] using (e.copySeparate 0 (by decide)).2
  have ret : t.rip+5#64 = base+486 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+486+(-2710) = copyPC base := by
    rw [BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=481) (h.code e) (by decide +kernel) pc live (dec481 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

end Quic.ExpandLabel.X86_64
