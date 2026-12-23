import Proofs.QuicHpCoreX86Zone

namespace Quic.HpCore.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def invoke (s t : Cpu) (target ret : Val) : Cpu :=
  {t with regs := {t.regs with rsp := spot s 1424}, rip := target, mem := t.mem.writeSize .q (spot s 1424) ret}

theorem invokeMem (s t : Cpu) (target ret : Val) :
    (invoke s t target ret).mem = t.mem.writeSize .q (spot s 1424) ret := rfl

theorem invokeStep (target ret : Val) (disp : Val) (live : t.ms = none)
    (stack : t.regs.rsp = spot s 1432) (resume : t.rip+5#64 = ret)
    (addr : ret+disp = target) (can : canonical target = true) :
    step ⟨.call (.rel disp),5⟩ t = invoke s t target ret := by
  have st : t.regs.rsp - BitVec.ofNat 64 Size.q.bytes = spot s 1424 := by
    change t.regs.rsp - 8 = _
    rw [stack];unfold spot atByte;rw [BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  rw [call_effect t _ live (by rw [resume,addr];exact can),resume,addr]
  simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
  rw [st]
  rfl

theorem call107 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+107)
    (live : t.ms = none) (sp : t.regs.rsp = staging s)
    (can : canonical (childPC os base) = true) :
    Path base t [⟨base+107,5,[(.write,staging s-8,8)]⟩]
      (invoke s t (childPC os base) (base+112)) := by
  have ret : t.rip+5#64 = base+112 := by rw [pc,BitVec.add_assoc];rfl
  have st : t.regs.rsp = spot s 1432 := by rw [sp]; unfold staging spot atByte bottom; bv_omega
  let d : Val := if win os then -42400 else 75392
  have dest : base+112+d = childPC os base := by
    unfold childPC d
    split <;> bv_omega
  have dec : decode (((x86Image (win os)).drop 107).take (width 107)) = some ⟨.call (.rel d), 5⟩ := by
    rw [dec107]; unfold d; split <;> rfl
  have p := one (s:=t) (off:=107) code (by decide +kernel) pc live dec
    (invokeStep _ _ _ live st ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

end Quic.HpCore.X86_64
