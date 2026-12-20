import Proofs.QuicFramesOutX86ClearSites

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

def cleared (flags : UInt64) := (flags &&& ~~~512).toBitVec

def clearLog (b : Buffers) : List Event :=
  [⟨b.entry+595,8,[(.read,b.connection+72,8),(.write,b.connection+72,8)]⟩,
   ⟨b.entry+603,5,[]⟩]

theorem clearScope (e : Loaded l a) : Scoped os.profile a.b (clearLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.connection+72) 8 := .inl (flagRange g).1
  have wr : writes os.profile a.b (a.b.connection+72) 8 := Field.write a.b os.profile .flags
  refine Scoped.cons (g.observed (d := 595)
    (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr
  refine Scoped.cons (g.observed (d := 603)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem clearControl (e : Loaded l a) (h : Active a s 595 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (data : wordAt m (a.b.connection+72) = flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (clearLog a.b) s t ∧
      Active a t 1242 n ∧
      Installed os.profile a.b (written m (a.b.connection+72) (cleared flags)) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have hit := (flagRange g).1
  have fit := subvalid g.state hit
  have value : guardWord a.b s = flags.toBitVec :=
    (Quic.TPWrite.X86_64.read_word _ _ fit).trans ((bank.arenaWord g hit).trans data)
  unfold guardWord at value
  have wr : writes os.profile a.b (a.b.connection+72) 8 := Field.write a.b os.profile .flags
  let u := inst595 s
  have p0 : s.rip = a.b.entry+595 := h.pc
  have path := at_inst595 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at path
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8),(.write,s.regs.rbx+72,8)]⟩] s u at path
  rw [p0,h.connection] at path
  have pc : u.rip = a.b.entry+603 := by
    change s.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.writeSize .q (a.b.connection+72) (cleared flags) := by
    change s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551103) = _
    rw [h.connection,value];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  have jump := at_inst603 (s := u) e frame h.live pc
  change Path engine os.profile a.b [⟨u.rip,5,[]⟩] u (inst603 u) at jump
  have target : u.rip+5+634 = a.b.entry+1242 := by
    rw [pc];simp only [BitVec.add_assoc];rfl
  have canon := (e.executable _ (g.site (d := 1242) (by rw [size os];decide))).2
  rw [pc] at jump
  erw [inst603,target,Cpu.setRipChecked,if_pos canon] at jump
  exact ⟨_,path.append jump,⟨frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank.writeState g hit mem⟩

end Quic.FramesOut.X86_64
