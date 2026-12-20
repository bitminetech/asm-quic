import Proofs.QuicAppFramesX86TestIndex
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {n : Nat} {index : Address}

def AtIndex (a : Invocation os) (s : Cpu) (m : Bytes) (n : Nat) (index : Address) :=
  Active a s 867 n ∧
  Installed os.profile a.b m (bytes s.mem) ((64,index)::dataSlots a)

def firstIndexLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+855,7,[(.read,b.connection+2184,8)]⟩,
   ⟨b.entry+862,5,[(.write,cell p b 64,8)]⟩]

theorem firstIndexScope (e : Loaded l a) : Scoped os.profile a.b (firstIndexLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 855)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2184,8)) (show reads os.profile a.b (a.b.connection+2184) 8 from .inl (g.connectionRead (i := 2184) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 862)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 64,8)) (g.cellWrite (i := 64) (by cases os <;> decide)))) ?_
  exact .empty

theorem firstIndex (e : Loaded l a) (h : Active a s (controlEnd .streams) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (first : wordAt m (a.b.connection+2184) = index) :
    ∃ t, Path engine os.profile a.b (firstIndexLog os.profile a.b) s t ∧ AtIndex a t m n index := by
  have valid : (a.b.connection+2184).toNat+8 ≤ 2^64 :=
    subvalid e.geometry.state (e.geometry.connectionRead (i := 2184) (by decide))
  have data : s.mem.readSize .q (a.b.connection+2184) = index := by
    rw [Quic.TPWrite.X86_64.read_word _ _ valid]
    exact (bank.connectionWord e.geometry (d := 2184) (by decide)).trans first
  have p0 : s.rip = a.b.entry + 855 := h.pc
  have value : s.mem.readSize .q (s.regs.rbx+2184) = index := by
    rw [h.connection]; exact data
  let u1 := inst855 s
  have r0 := at_inst855 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbx+2184,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have p1 : u1.rip = a.b.entry + 862 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst862 u1
  have r1 := at_inst862 (s := u1) e h.frame h.live p1
  have loc : u1.regs.rsp+64 = cell os.profile a.b 64 := by
    change s.regs.rsp+64 = _
    rw [h.sp];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,u1.regs.rsp+64,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  have g := e.geometry
  obtain ⟨f2,mem⟩ := store_at e (s := u1) h.frame (t := u2) (w := index)
    (g.cellWrite (i := 64) (by cases os <;> decide)) (by rw [← loc,← value];rfl)
  have pushed := bank.push (i := 64) (w := index) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,dataSlots,saved]) mem
  have p2 : u2.rip = a.b.entry + 867 := by
    change u1.rip + 5 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨_,r0.append r1,⟨f2,p2,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
    h.live,h.direction,h.ambient⟩,pushed⟩

end Quic.AppFrames.X86_64
