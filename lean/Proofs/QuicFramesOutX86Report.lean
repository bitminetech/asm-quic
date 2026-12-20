import Proofs.QuicFramesOutReport
import Proofs.QuicFramesOutX86ReportSites
import Proofs.QuicFramesOutX86Active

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

theorem savedBounds (a : Invocation os) :
    ∀ d v, (d,v) ∈ saved a.initial → d + 8 ≤ frame os.profile := by
  intro d v hit
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  have fs : frame os.profile = 216 := by cases os <;> rfl
  rw [fs]
  rcases hit with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

def reportLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1242,5,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+1247,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+1252,3,[(.write,b.report,8)]⟩,
   ⟨b.entry+1255,2,[]⟩]

theorem reportScope (e : Loaded l a) : Scoped os.profile a.b (reportLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1242)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 8,8))
      (show reads os.profile a.b (cell os.profile a.b 8) 8 from
        .inr (.inr (.inr (g.frameRead (d := 8) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 1247)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 16,8))
      (show reads os.profile a.b (cell os.profile a.b 16) 8 from
        .inr (.inr (.inr (g.frameRead (d := 16) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 1252)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.report,8))
      (reportWrite os.profile a.b))) ?_
  refine Scoped.cons (g.observed (d := 1255)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem reportExit {n : Nat} (e : Loaded l a) (c : Children Cpu)
    (h : Active a s 1242 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Route engine os.profile a.b c ((reportLog os.profile a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 0 ∧ bytes t.mem = reported a.b (bytes s.mem) n := by
  have g := e.geometry
  have slots : Saved os.profile a.b (bytes s.mem) (saved a.initial) :=
    ⟨bank.drop.drop.drop.value⟩
  have p0 : s.rip = a.b.entry+1242 := h.pc
  let u := inst1242 s
  have slot0 : (8,a.b.cursor) ∈ dataSlots a := by simp [dataSlots]
  have loc0 : s.regs.rsp+8 = cell os.profile a.b 8 := by
    change s.regs.rsp+8 = _
    rw [h.sp];rfl
  have read0 : s.mem.readSize .q (s.regs.rsp+8) = a.b.cursor := by
    rw [loc0,Quic.TPWrite.X86_64.read_word _ _ (bank.cellValid g slot0)]
    exact bank.value _ _ slot0
  have r0 := at_inst1242 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+8,8)]⟩] s u at r0
  rw [p0,loc0] at r0
  have p1 : u.rip = a.b.entry+1247 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let v := inst1247 u
  have slot1 : (16,a.b.report) ∈ dataSlots a := by simp [dataSlots]
  have loc1 : u.regs.rsp+16 = cell os.profile a.b 16 := by
    change s.regs.rsp+16 = _
    rw [h.sp];rfl
  have read1 : u.mem.readSize .q (u.regs.rsp+16) = a.b.report := by
    rw [loc1,Quic.TPWrite.X86_64.read_word _ _ (bank.cellValid g slot1)]
    exact bank.value _ _ slot1
  have r1 := at_inst1247 (s := u) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u.rip,5,[(.read,u.regs.rsp+16,8)]⟩] u v at r1
  rw [p1,loc1] at r1
  have p2 : v.rip = a.b.entry+1252 := by
    change u.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let w := inst1252 v
  have ptr : v.regs.rcx = a.b.report := read1
  have diff : v.regs.r12 = BitVec.ofNat 64 n := by
    change s.regs.r12 - s.mem.readSize .q (s.regs.rsp+8) = _
    rw [h.cursor,read0,cursorDiff]
  have r2 := at_inst1252 (s := v) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨v.rip,3,[(.write,v.regs.rcx,8)]⟩] v w at r2
  rw [p2,ptr] at r2
  obtain ⟨frame,stored⟩ := store_at (s := v) (t := w) (w := BitVec.ofNat 64 n) e h.frame
    (reportWrite _ _) (by rw [← ptr,← diff];rfl)
  have p3 : w.rip = a.b.entry+1255 := by
    change v.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let t := inst1255 w
  have r3 := at_inst1255 (s := w) e frame h.live p3
  change Path engine os.profile a.b [⟨w.rip,2,[]⟩] w t at r3
  rw [p3] at r3
  have p4 : t.rip = a.b.entry+1257 := by
    change w.rip+2 = _
    rw [p3,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (reportLog os.profile a.b) s t :=
    r0.append (r1.append (r2.append r3))
  have eq : bytes t.mem = reported a.b (bytes s.mem) n := stored
  exact ⟨t,.block path (reportScope e),⟨frame,h.live,p4,h.sp,h.ambient,
    slots.report g (savedBounds a) eq⟩,rfl,eq⟩

end Quic.FramesOut.X86_64
