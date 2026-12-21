import Proofs.QuicFramesOutX86PingFlags
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Cpu}

def pingPendingLog (b : Buffers) : List Event :=
  [⟨b.entry+1146,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+1154,2,[]⟩]

theorem pingPendingScope (e : Loaded l a) : Scoped os.profile a.b (pingPendingLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1146)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 1154)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pingPending (e : Loaded l a) (h : Active a s 1146 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (pingPendingLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 8192 = 0 then 1242 else 1156) n := by
  have p0 : s.rip = a.b.entry + 1146 := h.pc
  have value : s.mem.readSize .q (s.regs.rbx+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst1146 s
  have r0 := at_inst1146 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have p1 : u1.rip = a.b.entry + 1154 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst1154 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 (inst1154 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (pingPendingLog a.b) s (inst1154 u1) :=
    r0.append (r1)
  have branch : Cc.e.eval u1.flags = decide (flags &&& 8192 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 8192) s.undefBit.1 s.flags) = _
    rw [logicZero,value]
  rw [inst1154,branch] at path
  by_cases chosen : flags &&& 8192 = 0
  · have target : u1.rip+2+86 = a.b.entry+1242 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1242) = true :=
      (e.executable _ (e.geometry.site (d := 1242) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+1156 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def pingRoomLog (b : Buffers) : List Event :=
  [⟨b.entry+1156,3,[]⟩,
   ⟨b.entry+1159,2,[]⟩]

theorem pingRoomScope (e : Loaded l a) : Scoped os.profile a.b (pingRoomLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1156)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1159)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pingRoom (e : Loaded l a) (h : Active a s 1156 n) (fit : a.b.start + n ≤ 1184) :
    ∃ t, Path engine os.profile a.b (pingRoomLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if 1184 ≤ a.b.start+n then 1242 else 1161) n := by
  have eq : a.b.limit.toNat ≤ (a.b.atByte n).toNat ↔ 1184 ≤ a.b.start+n := by
    rw [e.geometry.limitNat,e.geometry.atByteNat fit];omega
  have p0 : s.rip = a.b.entry+1156 := h.pc
  let u1 := inst1156 s
  have r0 := at_inst1156 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+1159 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1159 (s := u1) e h.frame h.live p1
  have run : Path engine os.profile a.b (pingRoomLog a.b) s (inst1159 u1) := by
    simpa [pingRoomLog,observe,p1] using r0.append r1
  have cond : Cc.ae.eval u1.flags = decide (1184 ≤ a.b.start+n) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r12 s.regs.r13 s.flags) = _
    rw [unsignedCarry,h.cursor,h.limit]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];exact eq)
  rw [inst1159,cond] at run
  by_cases empty : 1184 ≤ a.b.start+n
  · have target : u1.rip+2+81 = a.b.entry+1242 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1242) = true := (e.executable _ (e.geometry.site (d := 1242) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos empty,target,Cpu.setRipChecked,if_pos canon] at run ⊢
    exact ⟨_,run,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+1161 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg empty,target] at run ⊢
    exact ⟨_,run,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
