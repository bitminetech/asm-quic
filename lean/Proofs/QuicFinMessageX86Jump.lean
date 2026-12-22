import Proofs.QuicFinMessageX86Prefix

namespace Quic.FinMessage.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinMessage.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def invoke (s t : Cpu) (target ret : Val) : Cpu :=
  {t with regs := {t.regs with rsp := (s.regs.rsp-96)}, rip := target, mem := t.mem.writeSize .q (s.regs.rsp-96) ret}

theorem invokeMem (s t : Cpu) (target ret : Val) :
    (invoke s t target ret).mem = t.mem.writeSize .q (s.regs.rsp-96) ret := rfl

theorem invokeStep (target ret : Val) (disp : Val) (live : t.ms = none)
    (stack : t.regs.rsp = (s.regs.rsp-88)) (resume : t.rip+5#64 = ret)
    (addr : ret+disp = target) (can : canonical target = true) :
    step ⟨.call (.rel disp),5⟩ t = invoke s t target ret := by
  have st : t.regs.rsp - BitVec.ofNat 64 Size.q.bytes = (s.regs.rsp-96) := by
    change t.regs.rsp - 8 = _
    rw [stack];rw [BitVec.sub_sub];rfl
  rw [call_effect t _ live (by rw [resume,addr];exact can),resume,addr]
  simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
  rw [st]
  rfl

theorem call48 (code : readsImage t.mem.read base (x86Image)) (pc : t.rip = base+48)
    (live : t.ms = none) (sp : t.regs.rsp = (s.regs.rsp-88))
    (can : canonical (macPC base) = true) :
    Path base t [⟨base+48,5,[(.write,(s.regs.rsp-88)-8,8)]⟩]
      (invoke s t (macPC base) (base+53)) := by
  have ret : t.rip+5#64 = base+53 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+53+(-2885) = macPC base := by
    rw [BitVec.add_assoc,macPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=48) code (by decide +kernel) pc live (dec48)
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

end Quic.FinMessage.X86_64
