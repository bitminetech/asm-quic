import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86Unsent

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

variable {n : Nat}

def loadStreamLimitLog (b : Buffers) : List Event :=
  [⟨b.entry+1071,4,[(.read,b.stream+120,8)]⟩,
   ⟨b.entry+1075,3,[]⟩,
   ⟨b.entry+1078,2,[]⟩]

theorem loadStreamLimitScope (e : Loaded l a) : Scoped os.profile a.b (loadStreamLimitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1071)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+120,8)) (show reads os.profile a.b (a.b.stream+120) 8 from
        .inl (g.streamRead (i := 120) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1075)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1078)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def clampStreamLog (b : Buffers) (q : Quic.StreamOut.State) :=
  if q.sent ≤ b.q.txMax then loadStreamLimitLog b else loadStreamLimitLog b ++ [⟨b.entry+1080,2,[]⟩]

theorem clampStreamScope (e : Loaded l a) (q : Quic.StreamOut.State) :
    Scoped os.profile a.b (clampStreamLog a.b q) := by
  unfold clampStreamLog
  split
  · exact loadStreamLimitScope e
  · exact (loadStreamLimitScope e).append (.cons (e.geometry.observed (d := 1080)
      (by rw [size os];decide) (by decide) noAccess) .empty)

theorem clampStream (e : Loaded l a) (src : CreditAt a s q 1071 n)
    (data : LiveWords a.b q (s.mem.readSize .q)) :
    ∃ t, Path engine os.profile a.b (clampStreamLog a.b q) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 1082 n ∧ t.regs.rax.toNat = (a.b.q.txMax - q.sent) := by
  have h := src.active
  have p0 : s.rip = a.b.entry+1071 := h.pc
  have cap : (s.mem.readSize .q (s.regs.rbp+120)).toNat = a.b.q.txMax := by
    rw [h.stream];exact data.tx
  have used : (s.regs.r8).toNat = q.sent := src.sent
  let u1 := inst1071 s
  have r0 := at_inst1071 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+120,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have p1 : u1.rip = a.b.entry+1075 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1075 u1
  have r1 := at_inst1075 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+1078 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1078 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 (inst1078 u2) at r2
  rw [p2] at r2
  have path : Path engine os.profile a.b (loadStreamLimitLog a.b) s (inst1078 u2) :=
    r0.append (r1.append (r2))
  have branch : Cc.ae.eval u2.flags = decide (q.sent ≤ a.b.q.txMax) := by
    change Cc.ae.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbp+120)) (s.regs.r8) u1.flags) = _
    rw [unsignedCarry,cap,used]
  rw [inst1078,branch] at path
  unfold clampStreamLog
  by_cases ok : q.sent ≤ a.b.q.txMax
  · have target : u2.rip+2+2 = a.b.entry+1082 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1082) = true :=
      (e.executable _ (e.geometry.site (d := 1082) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos ok,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.sent,src.last,src.bytesLeft⟩,wordSub cap used ok⟩
  · have target : u2.rip+2 = a.b.entry+1080 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg ok,target] at path ⊢
    let v : Cpu := {u2 with rip := a.b.entry+1080}
    have tailPath := at_inst1080 (s := v) e h.frame h.live rfl
    change Path engine os.profile a.b [⟨a.b.entry+1080,2,[]⟩] v (inst1080 v) at tailPath
    have pc : v.rip+2 = a.b.entry+1082 := by
      change a.b.entry+1080+2 = _
      rw [BitVec.add_assoc];rfl
    exact ⟨_,path.append tailPath,rfl,⟨⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.sent,src.last,src.bytesLeft⟩,
      (Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge ok))).symm⟩

end Quic.StreamOut.X86_64
