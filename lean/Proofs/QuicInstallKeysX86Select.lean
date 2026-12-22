import Proofs.QuicInstallKeysX86Start
namespace Quic.InstallKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Direction} {done : List UInt8}


structure Selected (base : Val) (s t : Cpu) : Prop extends Resident base s t [], Held base s t where
  pc : t.rip = base+50
  sp : t.regs.rsp = s.regs.rsp-88
  rx : t.regs.r13 = (args (pointers base s) s.mem.read .rx).secret

def selectLog (base sp conn r : Val) : List Event :=
  [⟨base+36,5,[(.read,conn+16,8)]⟩,⟨base+41,2,[]⟩] ++
    if r = 0 then [⟨base+43,3,[]⟩,⟨base+46,4,[(.write,sp-88,8)]⟩] else []

theorem selectPath (e : Entry base s) (h : Pending base s t) :
    ∃ u, Path base t (selectLog base s.regs.rsp s.regs.rbx (role (pointers base s) s.mem.read)) u ∧
      Selected base s u := by
  have code := h.image e (by decide)
  have test := single36 (s:=t) code h.pc h.live
  rw [h.conn] at test
  let a := op36 t
  have pc : a.rip = base+41 := by
    change t.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have jump := single41 (s:=a) code pc h.live
  have branch : Cc.ne.eval a.flags = decide (role (pointers base s) s.mem.read ≠ 0) := by
    unfold a op36
    rw [different,h.roleRead e]
  unfold selectLog
  by_cases z : role (pointers base s) s.mem.read = 0
  · rw [if_pos z]
    let b := {a with rip := a.rip+2}
    have eq : op41 a = b := by simp [op41,branch,z,b]
    rw [eq] at jump
    have loc : b.rip = base+43 := by
      change a.rip+2 = _
      rw [pc,BitVec.add_assoc];rfl
    have mv := single43 (s:=b) code loc h.live
    let c := op43 b
    have here : c.rip = base+46 := by
      change b.rip+3 = _
      rw [loc,BitVec.add_assoc];rfl
    have store := single46 (s:=c) code here h.live
    have sp : c.regs.rsp = s.regs.rsp-88 := h.sp
    rw [sp] at store
    have mem : (op46 c).mem = t.mem.writeSize .q (spillAddress s 11) s.regs.rsi := by
      have client : c.regs.rsi = s.regs.rsi := h.client
      unfold op46
      rw [sp,client];rfl
    refine ⟨op46 c,test.trans (jump.trans (mv.trans store)),
      h.store (j:=11) (by decide) (by decide) e _ (by decide) mem h.live h.df,
      ⟨h.space,?_⟩,?_,h.sp,?_⟩
    · rw [mem,read_write_word]
      simp only [args,choose,if_pos z];rfl
    · change c.rip+4 = _
      rw [here,BitVec.add_assoc];rfl
    · simp only [args,choose,if_pos z];exact h.server
  · rw [if_neg z]
    let b := {a with rip := base+50}
    have eq : op41 a = b := by
      have valid : canonical (base+50) = true := e.codeValid 50 (by decide)
      have target : a.rip+2+7 = base+50 := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];rfl
      simp only [op41,branch,decide_eq_true z,if_true,Cpu.setRipChecked,target,valid];rfl
    rw [eq] at jump
    refine ⟨b,test.trans jump,⟨h.live,h.df,h.stack,h.progress⟩,⟨h.space,?_⟩,rfl,h.sp,?_⟩
    · simp only [args,choose,if_neg z];exact h.tx
    · simp only [args,choose,if_neg z];exact h.rx

end Quic.InstallKeys.X86_64
