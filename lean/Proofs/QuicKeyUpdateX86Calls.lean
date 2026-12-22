import Proofs.QuicKeyUpdateX86OpsPre
import Proofs.QuicKeyUpdateX86OpsLoop
import Proofs.QuicKeyUpdateX86OpsPost
import Proofs.QuicKeyUpdateX86Transfer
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


theorem call71 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+71) (sp : t.regs.rsp = work s) :
    Path base t [⟨base+71,5,[(.write,work s-8,8)]⟩] (pushReturn base s t (copyPC base) 76) := by
  have link : t.rip+5#64 = base+76 := by rw [pc,BitVec.add_assoc];rfl
  have target : t.rip+5#64+(-21068) = copyPC base := by
    rw [link,copyPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have can : canonical (copyPC base) = true := by simpa [offset] using (e.copySeparate 0 (by decide)).2.2
  have stepEq : step ⟨.call (.rel (-21068)), 5⟩ t = pushReturn base s t (copyPC base) 76 := by
    rw [call_effect t (-21068) r.live (by rw [target];exact can),target,link]
    change {t with regs := {t.regs with rsp := t.regs.rsp - 8}, rip := copyPC base, mem := t.mem.writeSize .q (t.regs.rsp - 8) (base+76)} = _
    rw [sp,work,BitVec.sub_sub];rfl
  have path := one (s:=t) (off:=71) (r.image e) (by decide +kernel) pc r.live dec71 stepEq
  unfold observe at path
  rw [pc,sp] at path
  exact path

theorem call146 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+146) (sp : t.regs.rsp = work s) :
    Path base t [⟨base+146,5,[(.write,work s-8,8)]⟩] (pushReturn base s t (copyPC base) 151) := by
  have link : t.rip+5#64 = base+151 := by rw [pc,BitVec.add_assoc];rfl
  have target : t.rip+5#64+(-21143) = copyPC base := by
    rw [link,copyPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have can : canonical (copyPC base) = true := by simpa [offset] using (e.copySeparate 0 (by decide)).2.2
  have stepEq : step ⟨.call (.rel (-21143)), 5⟩ t = pushReturn base s t (copyPC base) 151 := by
    rw [call_effect t (-21143) r.live (by rw [target];exact can),target,link]
    change {t with regs := {t.regs with rsp := t.regs.rsp - 8}, rip := copyPC base, mem := t.mem.writeSize .q (t.regs.rsp - 8) (base+151)} = _
    rw [sp,work,BitVec.sub_sub];rfl
  have path := one (s:=t) (off:=146) (r.image e) (by decide +kernel) pc r.live dec146 stepEq
  unfold observe at path
  rw [pc,sp] at path
  exact path

theorem call224 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+224) (sp : t.regs.rsp = work s) :
    Path base t [⟨base+224,5,[(.write,work s-8,8)]⟩] (pushReturn base s t (expandPC base) 229) := by
  have link : t.rip+5#64 = base+229 := by rw [pc,BitVec.add_assoc];rfl
  have target : t.rip+5#64+(-18997) = expandPC base := by
    rw [link,expandPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have can : canonical (expandPC base) = true := e.expandValid
  have stepEq : step ⟨.call (.rel (-18997)), 5⟩ t = pushReturn base s t (expandPC base) 229 := by
    rw [call_effect t (-18997) r.live (by rw [target];exact can),target,link]
    change {t with regs := {t.regs with rsp := t.regs.rsp - 8}, rip := expandPC base, mem := t.mem.writeSize .q (t.regs.rsp - 8) (base+229)} = _
    rw [sp,work,BitVec.sub_sub];rfl
  have path := one (s:=t) (off:=224) (r.image e) (by decide +kernel) pc r.live dec224 stepEq
  unfold observe at path
  rw [pc,sp] at path
  exact path

theorem call273 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+273) (sp : t.regs.rsp = work s) :
    Path base t [⟨base+273,5,[(.write,work s-8,8)]⟩] (pushReturn base s t (copyPC base) 278) := by
  have link : t.rip+5#64 = base+278 := by rw [pc,BitVec.add_assoc];rfl
  have target : t.rip+5#64+(-21270) = copyPC base := by
    rw [link,copyPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have can : canonical (copyPC base) = true := by simpa [offset] using (e.copySeparate 0 (by decide)).2.2
  have stepEq : step ⟨.call (.rel (-21270)), 5⟩ t = pushReturn base s t (copyPC base) 278 := by
    rw [call_effect t (-21270) r.live (by rw [target];exact can),target,link]
    change {t with regs := {t.regs with rsp := t.regs.rsp - 8}, rip := copyPC base, mem := t.mem.writeSize .q (t.regs.rsp - 8) (base+278)} = _
    rw [sp,work,BitVec.sub_sub];rfl
  have path := one (s:=t) (off:=273) (r.image e) (by decide +kernel) pc r.live dec273 stepEq
  unfold observe at path
  rw [pc,sp] at path
  exact path

theorem call363 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+363) (sp : t.regs.rsp = work s) :
    Path base t [⟨base+363,5,[(.write,work s-8,8)]⟩] (pushReturn base s t (childPC base) 368) := by
  have link : t.rip+5#64 = base+368 := by rw [pc,BitVec.add_assoc];rfl
  have target : t.rip+5#64+(-18592) = childPC base := by
    rw [link,childPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have can : canonical (childPC base) = true := e.childValid
  have stepEq : step ⟨.call (.rel (-18592)), 5⟩ t = pushReturn base s t (childPC base) 368 := by
    rw [call_effect t (-18592) r.live (by rw [target];exact can),target,link]
    change {t with regs := {t.regs with rsp := t.regs.rsp - 8}, rip := childPC base, mem := t.mem.writeSize .q (t.regs.rsp - 8) (base+368)} = _
    rw [sp,work,BitVec.sub_sub];rfl
  have path := one (s:=t) (off:=363) (r.image e) (by decide +kernel) pc r.live dec363 stepEq
  unfold observe at path
  rw [pc,sp] at path
  exact path

theorem call394 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+394) (sp : t.regs.rsp = work s) :
    Path base t [⟨base+394,5,[(.write,work s-8,8)]⟩] (pushReturn base s t (nextPC base) 399) := by
  have link : t.rip+5#64 = base+399 := by rw [pc,BitVec.add_assoc];rfl
  have target : t.rip+5#64+(-527) = nextPC base := by
    rw [link,nextPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have can : canonical (nextPC base) = true := e.nextValid
  have stepEq : step ⟨.call (.rel (-527)), 5⟩ t = pushReturn base s t (nextPC base) 399 := by
    rw [call_effect t (-527) r.live (by rw [target];exact can),target,link]
    change {t with regs := {t.regs with rsp := t.regs.rsp - 8}, rip := nextPC base, mem := t.mem.writeSize .q (t.regs.rsp - 8) (base+399)} = _
    rw [sp,work,BitVec.sub_sub];rfl
  have path := one (s:=t) (off:=394) (r.image e) (by decide +kernel) pc r.live dec394 stepEq
  unfold observe at path
  rw [pc,sp] at path
  exact path

end Quic.KeyUpdate.X86_64
