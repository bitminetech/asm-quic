import Proofs.QuicStreamNewX86Identity
import Proofs.QuicRxLimitsX86_64Flags

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def creditLog (p : Buffers) (l : Layout) (i : Nat) (pending : Bool) : List Event :=
  [⟨p.entry + 144, 2, []⟩,
   ⟨p.entry + 146, 4, []⟩,
   ⟨p.entry + 150, 3, []⟩,
   ⟨p.entry + 153, 8, [(.read, ptr p (l.base.conn + (if pending then 2072 else 2064)), 8)]⟩,
   ⟨p.entry + 161, 4, [(.write, ptr p (l.base.slot i) + 120, 8)]⟩]

theorem credit_field (e : Loaded load a) (k : Building a i 4 s 144)
    (id : s.regs.rdx = BitVec.ofNat 64 ((StreamNew.decode (request a)).id)) :
    ∃ t, Runs a (creditLog (buffers a) a.input.layout i ((StreamNew.decode (request a)).pending)) s t ∧
      Building a i 5 t 165 ∧ t.regs.rax = (if (StreamNew.decode (request a)).pending then 1 else 0) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p36 := c.atPC (off := 144) k.pc
  let u37 := op31c0 s
  have r36 := site36 e p36
  have p37 : At a u37 146 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 2 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  let u38 : Cpu := {u37 with flags := Flags.sub .q u37.regs.rdx (-1) u37.flags, rip := u37.rip+4}
  have r37 := site37 e p37
  have p38 : At a u38 150 := by
    refine ⟨?_,c.live,c.frame⟩
    change u37.rip + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  let u39 : Cpu := {u38 with regs := {u38.regs with rax := Value.writeView .b u38.regs.rax (if Cc.e.eval u38.flags then 1 else 0)}, rip := u38.rip+3}
  have r38 := site38 e p38
  have p39 : At a u39 153 := by
    refine ⟨?_,c.live,c.frame⟩
    change u38.rip + 3 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  let u40 : Cpu := {u39 with regs := {u39.regs with rcx := u39.mem.readSize .q (u39.regs.rbx+u39.regs.rax*8+2064)}, rip := u39.rip+8}
  have r39 := site39 e p39
  have p40 : At a u40 161 := by
    refine ⟨?_,c.live,c.frame⟩
    change u39.rip + 8 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  have test : Cc.e.eval u38.flags = (StreamNew.decode (request a)).pending := by
    change Cc.e.eval (Flags.sub .q s.regs.rdx (-1) u37.flags) = _
    rw [id,Quic.RxLimits.X86_64.cmp_e]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,pending_iff]
  have mask : u39.regs.rax = (if (StreamNew.decode (request a)).pending then 1 else 0) := by
    change Value.writeView .b 0 (if Cc.e.eval u38.flags then 1 else 0) = _
    rw [test]
    cases (StreamNew.decode (request a)).pending <;> rfl
  have addr : u39.regs.rbx + u39.regs.rax * 8 + 2064 =
      ptr (buffers a) (a.input.layout.base.conn + (if (StreamNew.decode (request a)).pending then 2072 else 2064)) := by
    have eq : u39.regs.rbx = ptr (buffers a) a.input.layout.base.conn := k.conn
    rw [eq,mask,BitVec.add_assoc]
    cases (StreamNew.decode (request a)).pending
    · exact ptr_add _ _ 2064
    · exact ptr_add _ _ 2072
  have limit := room.connection
  have within : a.input.layout.base.conn + (if (StreamNew.decode (request a)).pending then 2072 else 2064) + 8 ≤
      (buffers a).extent := by split <;> omega
  have read := c.read e within
  rw [k.before (by split <;> omega)] at read
  have fitW : (a.input.layout.base.slot i) + 120 + 8 ≤ (buffers a).extent := by omega
  have dst : u40.regs.r13 + 120 = ptr (buffers a) ((a.input.layout.base.slot i) + 120) := by
    have eq : u40.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 120
  have grant : inside (buffers a).stateRegion (u40.regs.r13 + 120) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : u40.regs.rcx = BitVec.ofNat 64 (credit a.input.layout (original a) (StreamNew.decode (request a))) := by
    change s.mem.readSize .q (u39.regs.rbx + u39.regs.rax*8 + 2064) = _
    rw [addr]; exact read
  let u41 : Cpu := {u40 with mem := u40.mem.writeSize .q (u40.regs.r13+120) u40.regs.rcx, rip := u40.rip+4}
  have r40 := site40 e p40
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u41) (w := u40.regs.rcx) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : credit a.input.layout (original a) (StreamNew.decode (request a)) < 2^64 := eight_bound _ _
  obtain ⟨view,spill⟩ := c.stored e (t := u41) fitW bound mem
  have p41 : At a u41 165 := by
    refine ⟨?_,c.live,f⟩
    change u40.rip + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have path := ((((r36.append r37).append r38).append r39).append r40)
  have storeAddr : u40.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p36.pc,p37.pc,p38.pc,p39.pc,p40.pc,storeAddr,addr] at path
  exact ⟨u41,path,⟨k.ok,⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p41.pc,k.conn,k.slot⟩,mask⟩

def flagsLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 165, 3, []⟩,
   ⟨p.entry + 168, 4, [(.write, ptr p (l.base.slot i) + 48, 8)]⟩]

theorem flags_field (e : Loaded load a) (k : Building a i 5 s 165)
    (mask : s.regs.rax = (if (StreamNew.decode (request a)).pending then 1 else 0)) :
    ∃ t, Runs a (flagsLog (buffers a) a.input.layout i) s t ∧
      Building a i 6 t 172 := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p41 := c.atPC (off := 165) k.pc
  let u42 := op83c802 s
  have r41 := site41 e p41
  have p42 : At a u42 168 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 48 + 8 ≤ (buffers a).extent := by omega
  have dst : u42.regs.r13 + 48 = ptr (buffers a) ((a.input.layout.base.slot i) + 48) := by
    have eq : u42.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 48
  have grant : inside (buffers a).stateRegion (u42.regs.r13 + 48) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : u42.regs.rax = BitVec.ofNat 64 (if (StreamNew.decode (request a)).pending then 3 else 2) := by
    change Value.trunc .d ((Value.trunc .d s.regs.rax) ||| 2#64) = _
    rw [mask]
    cases (StreamNew.decode (request a)).pending <;> rfl
  let u43 : Cpu := {u42 with mem := u42.mem.writeSize .q (u42.regs.r13+48) u42.regs.rax, rip := u42.rip+4}
  have r42 := site42 e p42
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u43) (w := u42.regs.rax) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : (if (StreamNew.decode (request a)).pending then 3 else 2) < 2^64 := by split <;> decide
  obtain ⟨view,spill⟩ := c.stored e (t := u43) fitW bound mem
  have p43 : At a u43 172 := by
    refine ⟨?_,c.live,f⟩
    change u42.rip + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have path := (r41.append r42)
  have storeAddr : u42.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p41.pc,p42.pc,storeAddr] at path
  exact ⟨u43,path,⟨k.ok,⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p43.pc,k.conn,k.slot⟩⟩

end Quic.StreamNew.X86_64
