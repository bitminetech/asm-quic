import Proofs.QuicHkdfExtractX86Leaf

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def invoke (s t : Cpu) (target ret : Val) : Cpu :=
  {t with regs := {t.regs with rsp := spot s 840}, rip := target, mem := t.mem.writeSize .q (spot s 840) ret}

theorem invokeMem (s t : Cpu) (target ret : Val) :
    (invoke s t target ret).mem = t.mem.writeSize .q (spot s 840) ret := rfl

theorem invokeStep (target ret : Val) (disp : Val) (live : t.ms = none)
    (stack : t.regs.rsp = spot s 848) (resume : t.rip+5#64 = ret)
    (addr : ret+disp = target) (can : canonical target = true) :
    step ⟨.call (.rel disp),5⟩ t = invoke s t target ret := by
  have st : t.regs.rsp - BitVec.ofNat 64 Size.q.bytes = spot s 840 := by
    change t.regs.rsp - 8 = _
    rw [stack];unfold spot atByte;rw [BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  rw [call_effect t _ live (by rw [resume,addr];exact can),resume,addr]
  simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
  rw [st]
  rfl

theorem call103 (e : Entry os base s) (h : Fixed s t.mem) (pc : t.rip = base+103)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 848) :
    Path base t [⟨base+103,5,[(.write,spot s 848-8,8)]⟩]
      (invoke s t (zeroPC base) (base+108)) := by
  have can : canonical (zeroPC base) = true := by
    simpa [atByte] using (e.zeroSeparate 0 (by decide)).2
  have ret : t.rip+5#64 = base+108 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+108+(-19772) = zeroPC base := by
    rw [BitVec.add_assoc,zeroPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=103) (h.code e) (by decide +kernel) pc live (dec103 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call134 (e : Entry os base s) (h : Fixed s t.mem) (pc : t.rip = base+134)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 848) :
    Path base t [⟨base+134,5,[(.write,spot s 848-8,8)]⟩]
      (invoke s t (zeroPC base) (base+139)) := by
  have can : canonical (zeroPC base) = true := by
    simpa [atByte] using (e.zeroSeparate 0 (by decide)).2
  have ret : t.rip+5#64 = base+139 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+139+(-19803) = zeroPC base := by
    rw [BitVec.add_assoc,zeroPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=134) (h.code e) (by decide +kernel) pc live (dec134 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call196 (e : Entry os base s) (h : Fixed s t.mem) (pc : t.rip = base+196)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 848) :
    Path base t [⟨base+196,5,[(.write,spot s 848-8,8)]⟩]
      (invoke s t (copyPC base) (base+201)) := by
  have can : canonical (copyPC base) = true := by
    simpa [atByte] using (e.copySeparate 0 (by decide)).2
  have ret : t.rip+5#64 = base+201 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+201+(-19881) = copyPC base := by
    rw [BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=196) (h.code e) (by decide +kernel) pc live (dec196 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call284 (e : Entry os base s) (h : Fixed s t.mem) (pc : t.rip = base+284)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 848) :
    Path base t [⟨base+284,5,[(.write,spot s 848-8,8)]⟩]
      (invoke s t (copyPC base) (base+289)) := by
  have can : canonical (copyPC base) = true := by
    simpa [atByte] using (e.copySeparate 0 (by decide)).2
  have ret : t.rip+5#64 = base+289 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+289+(-19969) = copyPC base := by
    rw [BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=284) (h.code e) (by decide +kernel) pc live (dec284 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

end Quic.HkdfExtract.X86_64
