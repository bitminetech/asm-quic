import Proofs.QuicFinishedMacX86Ops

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

def invoke (s t : Cpu) (target ret : Val) : Cpu :=
  {t with regs := {t.regs with rsp := spot s 1432}, rip := target, mem := t.mem.writeSize .q (spot s 1432) ret}

theorem invokeMem (s t : Cpu) (target ret : Val) :
    (invoke s t target ret).mem = t.mem.writeSize .q (spot s 1432) ret := rfl

theorem invokeStep (target ret : Val) (disp : Val) (live : t.ms = none)
    (stack : t.regs.rsp = spot s 1440) (resume : t.rip+5#64 = ret)
    (addr : ret+disp = target) (can : canonical target = true) :
    step ⟨.call (.rel disp),5⟩ t = invoke s t target ret := by
  have st : t.regs.rsp - BitVec.ofNat 64 Size.q.bytes = spot s 1432 := by
    change t.regs.rsp - 8 = _
    rw [stack];unfold spot atByte;rw [BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  rw [call_effect t _ live (by rw [resume,addr];exact can),resume,addr]
  simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
  rw [st]
  rfl

theorem call105 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+105)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 1440)
    (can : canonical (expandPC base) = true) :
    Path base t [⟨base+105,5,[(.write,spot s 1440-8,8)]⟩]
      (invoke s t (expandPC base) (base+110)) := by
  have ret : t.rip+5#64 = base+110 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+110+(-18046) = expandPC base := by
    rw [BitVec.add_assoc,expandPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=105) code (by decide +kernel) pc live (dec105 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call113 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+113)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 1440)
    (can : canonical (hashPC base) = true) :
    Path base t [⟨base+113,5,[(.write,spot s 1440-8,8)]⟩]
      (invoke s t (hashPC base) (base+118)) := by
  have ret : t.rip+5#64 = base+118 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+118+(-646) = hashPC base := by
    rw [BitVec.add_assoc,hashPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=113) code (by decide +kernel) pc live (dec113 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call174 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+174)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 1440)
    (can : canonical (copyPC base) = true) :
    Path base t [⟨base+174,5,[(.write,spot s 1440-8,8)]⟩]
      (invoke s t (copyPC base) (base+179)) := by
  have ret : t.rip+5#64 = base+179 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+179+(-20339) = copyPC base := by
    rw [BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=174) code (by decide +kernel) pc live (dec174 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

end Quic.FinishedMac.X86_64
