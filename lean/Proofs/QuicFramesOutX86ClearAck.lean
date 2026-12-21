import Proofs.QuicFramesOutX86AckTest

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

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

def maskedKeys (flags : UInt64) := (flags &&& ~~~16).toBitVec

def clearAckLog (b : Buffers) : List Event :=
  [⟨b.entry+274,4,[(.read,b.sprec,8),(.write,b.sprec,8)]⟩,
   ⟨b.entry+278,5,[]⟩]

theorem clearAckScope (e : Loaded l a) : Scoped os.profile a.b (clearAckLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.sprec) 8 := .inl (Field.valid g .keys)
  have wr : writes os.profile a.b (a.b.sprec) 8 := Field.write a.b os.profile .keys
  refine Scoped.cons (g.observed (d := 274)
    (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr
  refine Scoped.cons (g.observed (d := 278)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem clearAckControl (e : Loaded l a) (h : Active a s 274 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (data : wordAt m (a.b.sprec) = flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (clearAckLog a.b) s t ∧
      Active a t 608 n ∧
      Installed os.profile a.b (written m (a.b.sprec) (maskedKeys flags)) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have hit := (Field.valid g .keys)
  have fit := subvalid g.state hit
  have value : s.mem.readSize .q a.b.sprec = flags.toBitVec :=
    (Quic.TPWrite.X86_64.read_word _ _ fit).trans ((bank.arenaWord g hit).trans data)
  have wr : writes os.profile a.b (a.b.sprec) 8 := Field.write a.b os.profile .keys
  let u := inst274 s
  have p0 : s.rip = a.b.entry+274 := h.pc
  have path := at_inst274 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at path
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.r14,8),(.write,s.regs.r14,8)]⟩] s u at path
  rw [p0,h.sprec] at path
  have pc : u.rip = a.b.entry+278 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.writeSize .q (a.b.sprec) (maskedKeys flags) := by
    change s.mem.writeSize .q (s.regs.r14) (s.mem.readSize .q (s.regs.r14) &&& 18446744073709551599) = _
    rw [h.sprec,value];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  have jump := at_inst278 (s := u) e frame h.live pc
  change Path engine os.profile a.b [⟨u.rip,5,[]⟩] u (inst278 u) at jump
  have target : u.rip+5+325 = a.b.entry+608 := by
    rw [pc];simp only [BitVec.add_assoc];rfl
  have canon := (e.executable _ (g.site (d := 608) (by rw [size os];decide))).2
  rw [pc] at jump
  erw [inst278,target,Cpu.setRipChecked,if_pos canon] at jump
  exact ⟨_,path.append jump,⟨frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank.writeState g hit mem⟩

end Quic.FramesOut.X86_64
