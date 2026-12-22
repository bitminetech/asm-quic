import Proofs.QuicFinMessageX86Bytes

namespace Quic.FinMessage.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinMessage.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

structure Launch (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = macPC base
  live : t.ms = none
  forward : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-96
  dst : t.regs.r12 = s.regs.rdi
  secret : t.regs.rdi = s.regs.rsi
  output : t.regs.rsi = s.regs.rdi+4
  tls : t.regs.rbp = s.regs.rbp
  link : t.mem.readSize .q t.regs.rsp = base+53
  stable : Stable s t.mem
  data : Before (bottom s) 1920 (pointers base s) s.mem.read t.mem.read

def front (base : Val) (s : Cpu) := (saveLog base s.regs.rsp 6 ++ [⟨base+10,4,[]⟩]) ++
  [⟨base+14,3,[]⟩,⟨base+17,5,[(.write,s.regs.rdi,1)]⟩,
   ⟨base+22,6,[(.write,s.regs.rdi+1,1)]⟩,⟨base+28,6,[(.write,s.regs.rdi+2,1)]⟩,
   ⟨base+34,6,[(.write,s.regs.rdi+3,1)]⟩,⟨base+40,3,[]⟩,⟨base+43,5,[]⟩,
   ⟨base+48,5,[(.write,s.regs.rsp-88-8,8)]⟩]

theorem start (e : Entry os base s) : ∃ t, Path base s (front base s) t ∧ Launch base s t := by
  let t14 := adjust s
  have pc14 : t14.rip = base+14 := by
    change s.rip+10+4 = _
    rw [e.pc,BitVec.add_assoc];rfl
  have sp : t14.regs.rsp = s.regs.rsp-88 := by
    change s.regs.rsp-48-40 = _
    rw [BitVec.sub_sub];rfl
  have h14 : Stable s t14.mem := fun _ _ => rfl
  have p14 := single14 (s:=t14) (h14.code e) pc14 e.running
  let t17 := op14 t14
  have pc17 : t17.rip = base+17 := by
    change t14.rip+3 = _
    rw [pc14,BitVec.add_assoc];rfl
  have h17 : Stable s t17.mem := h14
  have p17 := single17 (s:=t17) (h17.code e) pc17 e.running
  let t22 := op17 t17
  have pc22 : t22.rip = base+22 := by
    change t17.rip+5 = _
    rw [pc17,BitVec.add_assoc];rfl
  have h22 : Stable s t22.mem := by
    have h := h17.byte e 20 (i:=0) (by decide)
    rw [show atByte s.regs.rdi 0 = s.regs.rdi from BitVec.add_zero _] at h
    exact h
  have p22 := single22 (s:=t22) (h22.code e) pc22 e.running
  let t28 := op22 t22
  have pc28 : t28.rip = base+28 := by
    change t22.rip+6 = _
    rw [pc22,BitVec.add_assoc];rfl
  have h28 : Stable s t28.mem := h22.byte e 0 (i:=1) (by decide)
  have p28 := single28 (s:=t28) (h28.code e) pc28 e.running
  let t34 := op28 t28
  have pc34 : t34.rip = base+34 := by
    change t28.rip+6 = _
    rw [pc28,BitVec.add_assoc];rfl
  have h34 : Stable s t34.mem := h28.byte e 0 (i:=2) (by decide)
  have p34 := single34 (s:=t34) (h34.code e) pc34 e.running
  let t40 := op34 t34
  have pc40 : t40.rip = base+40 := by
    change t34.rip+6 = _
    rw [pc34,BitVec.add_assoc];rfl
  have h40 : Stable s t40.mem := h34.byte e 32 (i:=3) (by decide)
  have p40 := single40 (s:=t40) (h40.code e) pc40 e.running
  let t43 := op40 t40
  have pc43 : t43.rip = base+43 := by
    change t40.rip+3 = _
    rw [pc40,BitVec.add_assoc];rfl
  have h43 : Stable s t43.mem := h40
  have p43 := single43 (s:=t43) (h43.code e) pc43 e.running
  let t48 := op43 t43
  have pc48 : t48.rip = base+48 := by
    change t43.rip+5 = _
    rw [pc43,BitVec.add_assoc];rfl
  have h48 : Stable s t48.mem := h43
  have call := call48 (s:=s) (t:=t48) (h48.code e) pc48 e.running sp e.target
  refine ⟨_,(prefixPath e).trans (p14.trans (p17.trans (p22.trans (p28.trans (p34.trans
    (p40.trans (p43.trans call))))))),rfl,e.running,e.forward,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · exact read_write_word (marked s) (s.regs.rsp-96) (base+53)
  · exact pushedStable e h48
  · exact before e

#print axioms start

end Quic.FinMessage.X86_64
