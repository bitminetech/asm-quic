import Proofs.QuicInitialDeriveX86Ops

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def invoke (s t : Cpu) (target ret : Val) : Cpu :=
  {t with regs := {t.regs with rsp := spot s 1528}, rip := target, mem := t.mem.writeSize .q (spot s 1528) ret}

theorem invokeMem (s t : Cpu) (target ret : Val) :
    (invoke s t target ret).mem = t.mem.writeSize .q (spot s 1528) ret := rfl

theorem invokeStep (target ret : Val) (disp : Val) (live : t.ms = none)
    (stack : t.regs.rsp = spot s 1536) (resume : t.rip+5#64 = ret)
    (addr : ret+disp = target) (can : canonical target = true) :
    step ⟨.call (.rel disp),5⟩ t = invoke s t target ret := by
  have st : t.regs.rsp - BitVec.ofNat 64 Size.q.bytes = spot s 1528 := by
    change t.regs.rsp - 8 = _
    rw [stack];unfold spot atByte;rw [BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  rw [call_effect t _ live (by rw [resume,addr];exact can),resume,addr]
  simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
  rw [st]
  rfl

theorem call110 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+110)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 1536)
    (can : canonical (copyPC base) = true) :
    Path base t [⟨base+110,5,[(.write,spot s 1536-8,8)]⟩]
      (invoke s t (copyPC base) (base+115)) := by
  have ret : t.rip+5#64 = base+115 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+115+(-3123) = copyPC base := by
    rw [BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=110) code (by decide +kernel) pc live (dec110 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call215 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+215)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 1536)
    (can : canonical (copyPC base) = true) :
    Path base t [⟨base+215,5,[(.write,spot s 1536-8,8)]⟩]
      (invoke s t (copyPC base) (base+220)) := by
  have ret : t.rip+5#64 = base+220 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+220+(-3228) = copyPC base := by
    rw [BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=215) code (by decide +kernel) pc live (dec215 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call328 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+328)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 1536)
    (can : canonical (expandPC base) = true) :
    Path base t [⟨base+328,5,[(.write,spot s 1536-8,8)]⟩]
      (invoke s t (expandPC base) (base+333)) := by
  have ret : t.rip+5#64 = base+333 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+333+(-1117) = expandPC base := by
    rw [BitVec.add_assoc,expandPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=328) code (by decide +kernel) pc live (dec328 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call345 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+345)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 1536)
    (can : canonical (derivePC base) = true) :
    Path base t [⟨base+345,5,[(.write,spot s 1536-8,8)]⟩]
      (invoke s t (derivePC base) (base+350)) := by
  have ret : t.rip+5#64 = base+350 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+350+(-590) = derivePC base := by
    rw [BitVec.add_assoc,derivePC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=345) code (by decide +kernel) pc live (dec345 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call389 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+389)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 1536)
    (can : canonical (expandPC base) = true) :
    Path base t [⟨base+389,5,[(.write,spot s 1536-8,8)]⟩]
      (invoke s t (expandPC base) (base+394)) := by
  have ret : t.rip+5#64 = base+394 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+394+(-1178) = expandPC base := by
    rw [BitVec.add_assoc,expandPC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=389) code (by decide +kernel) pc live (dec389 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem call406 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+406)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 1536)
    (can : canonical (derivePC base) = true) :
    Path base t [⟨base+406,5,[(.write,spot s 1536-8,8)]⟩]
      (invoke s t (derivePC base) (base+411)) := by
  have ret : t.rip+5#64 = base+411 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+411+(-651) = derivePC base := by
    rw [BitVec.add_assoc,derivePC,BitVec.sub_eq_add_neg];rfl
  have p := one (s:=t) (off:=406) code (by decide +kernel) pc live (dec406 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

def extractPC (w : Bool) (base : Val) := hmacPC w base + 272

theorem call284 (code : readsImage t.mem.read base (x86Image (win os))) (pc : t.rip = base+284)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 1536)
    (can : canonical (extractPC (win os) base) = true) :
    Path base t [⟨base+284,5,[(.write,spot s 1536-8,8)]⟩]
      (invoke s t (extractPC (win os) base) (base+289)) := by
  have ret : t.rip+5#64 = base+289 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+289+(if win os then (-42897 : Val) else 74895) = extractPC (win os) base := by
    unfold extractPC hmacPC
    cases win os <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have dec := dec284 (win os)
  have eq : (if win os then (⟨.call (.rel (-42897)),5⟩ : Instr) else ⟨.call (.rel 74895),5⟩) =
      ⟨.call (.rel (if win os then -42897 else 74895)),5⟩ := by cases win os <;> rfl
  rw [eq] at dec
  have p := one (s:=t) (off:=284) code (by decide +kernel) pc live dec
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

end Quic.InitialDerive.X86_64
