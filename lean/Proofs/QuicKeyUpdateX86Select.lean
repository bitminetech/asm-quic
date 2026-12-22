import Proofs.QuicKeyUpdateX86Seal
namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}


open Quic.ExpandLabel (collect)
open Quic.Copy.X86_64 (Executes)
variable {src : Val} {i k : Nat}

open Quic.NextRxKeys.X86_64 (wordRead)

theorem equalFlag (a : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .q a 0 f) = decide (a = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,allOnes]
  <;> bv_omega

def selectLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+311,7,[]⟩,
   ⟨base+318,5,[(.read,s.regs.rbx+16,8)]⟩,
   ⟨base+323,2,[]⟩] ++
    if role (pointers base s) s.mem.read = 0 then [] else [⟨base+325,4,[]⟩]

structure Chosen (base : Val) (s t : Cpu) : Prop extends Resident base s t where
  pc : t.rip = base+329
  sp : t.regs.rsp = work s
  space : t.regs.r12 = s.regs.rbx+1336
  arg : t.regs.rdi = ownSlot (pointers base s) s.mem.read

theorem selectAddress (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+311) :
    ∃ u, Path base t [⟨base+311,7,[]⟩] u ∧ Resident base s u ∧ u.rip = base+318 ∧
      u.regs.rdi = s.regs.rbx+1832 ∧ u.mem = t.mem ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.r12 = t.regs.r12 := by
  have next : t.rip+7 = base+318 := by rw [pc,BitVec.add_assoc];rfl
  exact ⟨op311 t,single311 (s:=t) (r.image e) pc r.live,⟨r.live,r.df,r.stack,r.owner,r.frame⟩,next,
    congrArg (fun a : Val => a+1832) r.owner,rfl,rfl,rfl⟩

theorem selectPath (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+311)
    (sp : t.regs.rsp = work s) (space : t.regs.r12 = s.regs.rbx+1336) :
    ∃ u, Path base t (selectLog base s) u ∧ Chosen base s u ∧ u.mem = t.mem := by
  obtain ⟨v311,p311,live,pc318,addr,mem,sp',space'⟩ := selectAddress e r pc
  have p318 := single318 (s:=v311) (live.image e) pc318 live.live
  have a318 : v311.regs.rbx = s.regs.rbx := live.owner
  rw [a318] at p318
  let v318 := op318 v311
  have pc323 : v318.rip = base+323 := by
    change v311.rip+5 = _
    rw [pc318,BitVec.add_assoc];rfl
  have p323 := single323 (s:=v318) (live.image e) pc323 live.live
  have flag : Cc.e.eval v318.flags = decide (role (pointers base s) s.mem.read = 0) := by
    change Cc.e.eval (Flags.sub .q (v311.mem.readSize .q (v311.regs.rbx+16)) 0 v311.flags) = _
    rw [equalFlag,live.roleEq e,wordRead];rfl
  have pc325 : v318.rip+2#64 = base+325 := by rw [pc323,BitVec.add_assoc];rfl
  unfold selectLog
  by_cases z : role (pointers base s) s.mem.read = 0
  · let u := {v318 with rip := base+329}
    have loc : v318.rip+2#64+4 = base+329 := by rw [pc325,BitVec.add_assoc];rfl
    have valid : canonical (base+329) = true := e.codeValid 329 (by decide)
    have eq : op323 v318 = u := by
      simp only [op323,flag,decide_eq_true z,if_true,Cpu.setRipChecked,loc,valid];rfl
    rw [eq] at p323
    rw [if_pos z,List.append_nil]
    refine ⟨u,p311.trans (p318.trans p323),⟨⟨live.live,live.df,live.stack,live.owner,live.frame⟩,rfl,sp'.trans sp,space'.trans space,?_⟩,mem⟩
    rw [ownSlot,if_pos z];exact addr
  · let u := {v318 with rip := base+325}
    have eq : op323 v318 = u := by
      simp only [op323,flag,decide_eq_false z,Bool.false_eq_true,if_false,pc325];rfl
    rw [eq] at p323
    rw [if_neg z]
    have p325 := single325 (s:=u) (live.image e) rfl live.live
    refine ⟨op325 u,(p311.trans (p318.trans p323)).trans p325,
      ⟨⟨live.live,live.df,live.stack,live.owner,live.frame⟩,?_,sp'.trans sp,space'.trans space,?_⟩,mem⟩
    · change base+325+4 = _
      rw [BitVec.add_assoc];rfl
    · rw [ownSlot,if_neg z]
      change v311.regs.rdi+32 = _
      rw [addr,BitVec.add_assoc];rfl

end Quic.KeyUpdate.X86_64
