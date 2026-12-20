import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86StreamClamp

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

def loadConnLimitLog (b : Buffers) : List Event :=
  [⟨b.entry+1090,7,[(.read,b.connection+2112,8)]⟩,
   ⟨b.entry+1097,7,[(.read,b.connection+2120,8)]⟩,
   ⟨b.entry+1104,2,[]⟩]

theorem loadConnLimitScope (e : Loaded l a) : Scoped os.profile a.b (loadConnLimitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1090)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2112,8)) (show reads os.profile a.b (a.b.connection+2112) 8 from
        .inl (g.connectionRead (i := 2112) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1097)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2120,8)) (show reads os.profile a.b (a.b.connection+2120) 8 from
        .inl (g.connectionRead (i := 2120) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1104)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def clampConnLog (b : Buffers) (q : Quic.StreamOut.State) :=
  if q.connSent ≤ b.q.connMax then loadConnLimitLog b else loadConnLimitLog b ++ [⟨b.entry+1106,2,[]⟩]

theorem clampConnScope (e : Loaded l a) (q : Quic.StreamOut.State) :
    Scoped os.profile a.b (clampConnLog a.b q) := by
  unfold clampConnLog
  split
  · exact loadConnLimitScope e
  · exact (loadConnLimitScope e).append (.cons (e.geometry.observed (d := 1106)
      (by rw [size os];decide) (by decide) noAccess) .empty)

theorem clampConn (e : Loaded l a) (src : CreditAt a s q 1090 n)
    (data : LiveWords a.b q (s.mem.readSize .q)) :
    ∃ t, Path engine os.profile a.b (clampConnLog a.b q) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 1108 n ∧ t.regs.rax.toNat = (a.b.q.connMax - q.connSent) := by
  have h := src.active
  have p0 : s.rip = a.b.entry+1090 := h.pc
  have cap : (s.mem.readSize .q (s.regs.rbx+2112)).toNat = a.b.q.connMax := by
    rw [h.connection];exact data.limit
  have used : (s.mem.readSize .q (s.regs.rbx+2120)).toNat = q.connSent := by
    rw [h.connection];exact data.charged
  let u1 := inst1090 s
  have r0 := at_inst1090 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbx+2112,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have p1 : u1.rip = a.b.entry+1097 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1097 u1
  have r1 := at_inst1097 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.read,s.regs.rbx+2120,8)]⟩] u1 u2 at r1
  rw [p1,h.connection] at r1
  have p2 : u2.rip = a.b.entry+1104 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1104 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 (inst1104 u2) at r2
  rw [p2] at r2
  have path : Path engine os.profile a.b (loadConnLimitLog a.b) s (inst1104 u2) :=
    r0.append (r1.append (r2))
  have branch : Cc.ae.eval u2.flags = decide (q.connSent ≤ a.b.q.connMax) := by
    change Cc.ae.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+2112)) (s.mem.readSize .q (s.regs.rbx+2120)) u1.flags) = _
    rw [unsignedCarry,cap,used]
  rw [inst1104,branch] at path
  unfold clampConnLog
  by_cases ok : q.connSent ≤ a.b.q.connMax
  · have target : u2.rip+2+2 = a.b.entry+1108 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1108) = true :=
      (e.executable _ (e.geometry.site (d := 1108) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos ok,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.sent,src.last,src.bytesLeft⟩,wordSub cap used ok⟩
  · have target : u2.rip+2 = a.b.entry+1106 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg ok,target] at path ⊢
    let v : Cpu := {u2 with rip := a.b.entry+1106}
    have tailPath := at_inst1106 (s := v) e h.frame h.live rfl
    change Path engine os.profile a.b [⟨a.b.entry+1106,2,[]⟩] v (inst1106 v) at tailPath
    have pc : v.rip+2 = a.b.entry+1108 := by
      change a.b.entry+1106+2 = _
      rw [BitVec.add_assoc];rfl
    exact ⟨_,path.append tailPath,rfl,⟨⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.sent,src.last,src.bytesLeft⟩,
      (Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge ok))).symm⟩

end Quic.StreamOut.X86_64
