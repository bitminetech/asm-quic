import Proofs.QuicOnAckX86Sweep
import Proofs.QuicOnAckX86ThroughRecord
import Proofs.QuicOnAckX86LookupSites
import Proofs.QuicOnAckX86SearchSites
import Proofs.QuicOnAckX86DetectionSites
import Proofs.QuicOnAckX86GrowthSites

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def scanSlots (a : Invocation os) (q : Request) (k : SpaceID) (m : Bytes) (z : Evidence) (n : Address) :=
  (8,n)::localSlots a q k m z

structure Indexed (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (n : Address) (s : Cpu) (i : Nat) : Prop where
  sweep : Sweep a q k m u z s i
  index : wordAt (bytes s.mem) (cell os.profile a.b 8) = n

variable {i : Nat}

theorem Indexed.bank (h : Indexed a q k m u z n s i) (e : Loaded l a) :
    Installed os.profile a.b u (bytes s.mem) (scanSlots a q k m z n) := by
  have g := e.geometry
  have b := h.sweep.bank
  refine ⟨b.outside,?_,?_⟩
  · intro d v mem
    rcases List.mem_cons.mp mem with eq|old
    · cases eq;exact h.index
    exact b.value _ _ old
  · intro d v mem
    rcases List.mem_cons.mp mem with eq|old
    · cases eq
      have fit : 8+8 ≤ frame os.profile := by cases os <;> decide
      exact ⟨g.frameWord fit (by decide),Quic.HeapAlloc.Registered.offset_nat g.frameValid fit (by decide),
        g.cellAlign fit (by decide)⟩
    exact b.aligned _ _ old

def retireInitLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+314,9,[(.write,cell p b 8,8)]⟩]

theorem retireInitScope (e : Loaded l a) : Scoped os.profile a.b (retireInitLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 314)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) (.inr (g.frameWord (off := 8) (by cases os <;> decide) (by decide))))) ?_
  exact .empty

theorem retireInit (e : Loaded l a) (h : Sweep a q k m u z s 314) :
    ∃ t, Path engine os.profile a.b (retireInitLog os.profile a.b) s t ∧
      Indexed a q k m u z 0 t 323 := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+314 := act.pc
  have r0 := at_inst314 (s := u0) e act.frame act.live p0
  let u1 := inst314 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,9,[(.write,u0.regs.rsp+8,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+323 := by
    change u0.rip+9 = _
    rw [p0,BitVec.add_assoc];rfl
  have fit : 8+8 ≤ frame os.profile := by cases os <;> decide
  obtain ⟨fr,mem⟩ := store_at e act.frame (t := u1) (x := cell os.profile a.b 8) (w := 0)
    (.inr (e.geometry.frameWord fit (by decide))) (by rw [← show u0.regs.rsp+8 = cell os.profile a.b 8 by rw [act.sp];rfl];rfl)
  have bank := h.bank.push e.geometry (i := 8) (w := 0) fit (by decide)
    (by unfold localSlots;split <;> simp [stageSlots,saved]) mem
  exact ⟨u1,r0,⟨⟨fr,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,bank.drop⟩,bank.value _ _ List.mem_cons_self⟩

def growthInitLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+695,9,[(.write,cell p b 8,8)]⟩]

theorem growthInitScope (e : Loaded l a) : Scoped os.profile a.b (growthInitLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 695)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) (.inr (g.frameWord (off := 8) (by cases os <;> decide) (by decide))))) ?_
  exact .empty

theorem growthInit (e : Loaded l a) (h : Sweep a q k m u z s 695) :
    ∃ t, Path engine os.profile a.b (growthInitLog os.profile a.b) s t ∧
      Indexed a q k m u z 0 t 704 := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+695 := act.pc
  have r0 := at_inst695 (s := u0) e act.frame act.live p0
  let u1 := inst695 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,9,[(.write,u0.regs.rsp+8,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+704 := by
    change u0.rip+9 = _
    rw [p0,BitVec.add_assoc];rfl
  have fit : 8+8 ≤ frame os.profile := by cases os <;> decide
  obtain ⟨fr,mem⟩ := store_at e act.frame (t := u1) (x := cell os.profile a.b 8) (w := 0)
    (.inr (e.geometry.frameWord fit (by decide))) (by rw [← show u0.regs.rsp+8 = cell os.profile a.b 8 by rw [act.sp];rfl];rfl)
  have bank := h.bank.push e.geometry (i := 8) (w := 0) fit (by decide)
    (by unfold localSlots;split <;> simp [stageSlots,saved]) mem
  exact ⟨u1,r0,⟨⟨fr,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,bank.drop⟩,bank.value _ _ List.mem_cons_self⟩

end Quic.OnAck.X86_64
