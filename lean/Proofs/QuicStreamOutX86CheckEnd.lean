import Proofs.QuicStreamOutLiveWords
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86RetrySites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

theorem DataAt.words {i : Nat} (e : Loaded l a) (src : DataAt a s i q) :
    LiveWords a.b q (s.mem.readSize .q) := by
  obtain ⟨_,m,bank,data⟩ := src
  have prior : Views (a.initial.mem.readSize .q) (bytes a.initial.mem) := fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok
  have now : Views (s.mem.readSize .q) (bytes s.mem) := fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok
  exact data.live e.geometry bank prior now e.fields

def checkEndLog (b : Buffers) : List Event :=
  [⟨b.entry+1021,4,[(.read,b.stream+104,8)]⟩,
   ⟨b.entry+1025,4,[(.read,b.stream+96,8)]⟩,
   ⟨b.entry+1029,2,[]⟩]

theorem checkEndScope (e : Loaded l a) : Scoped os.profile a.b (checkEndLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1021)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+104,8)) (show reads os.profile a.b (a.b.stream+104) 8 from
        .inl (g.streamRead (i := 104) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1025)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+96,8)) (show reads os.profile a.b (a.b.stream+96) 8 from
        .inl (g.streamRead (i := 96) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1029)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem checkEnd (e : Loaded l a) (src : DataAt a s 1021 q) :
    ∃ t, Path engine os.profile a.b (checkEndLog a.b) s t ∧
      DataAt a t (if q.sent < a.b.q.queue.written then 1057 else 1031) q := by
  have h := src.1
  have data := src.words e
  have p0 : s.rip = a.b.entry+1021 := h.pc
  have sent : (s.mem.readSize .q (s.regs.rbp+104)).toNat = q.sent := by
    rw [h.stream];exact data.sent
  have last : (s.mem.readSize .q (s.regs.rbp+96)).toNat = a.b.q.queue.written := by
    rw [h.stream];exact data.written
  let u := inst1021 s
  have r0 := at_inst1021 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+104,8)]⟩] s u at r0
  rw [p0,h.stream] at r0
  have p1 : u.rip = a.b.entry+1025 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let v := inst1025 u
  have r1 := at_inst1025 (s := u) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u.rip,4,[(.read,s.regs.rbp+96,8)]⟩] u v at r1
  rw [p1,h.stream] at r1
  have p2 : v.rip = a.b.entry+1029 := by
    change u.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1029 (s := v) e h.frame h.live p2
  change Path engine os.profile a.b [⟨v.rip,2,[]⟩] v (inst1029 v) at r2
  rw [p2] at r2
  have path : Path engine os.profile a.b (checkEndLog a.b) s (inst1029 v) :=
    r0.append (r1.append r2)
  have branch : Cc.b.eval v.flags = decide (q.sent < a.b.q.queue.written) := by
    change Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbp+104)) (s.mem.readSize .q (s.regs.rbp+96)) u.flags) = _
    rw [below,sent,last]
  rw [inst1029,branch] at path
  by_cases lt : q.sent < a.b.q.queue.written
  · have target : v.rip+2+26 = a.b.entry+1057 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1057) = true :=
      (e.executable _ (e.geometry.site (d := 1057) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos lt,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,src.step ⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩ rfl⟩
  · have target : v.rip+2 = a.b.entry+1031 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg lt,target] at path ⊢
    exact ⟨_,path,src.step ⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩ rfl⟩

end Quic.StreamOut.X86_64
