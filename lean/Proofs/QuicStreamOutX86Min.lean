import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86ConnClamp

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

variable {n bound : Nat}

def minStreamCheckLog (b : Buffers) : List Event :=
  [⟨b.entry+1082,3,[]⟩,
   ⟨b.entry+1085,2,[]⟩]

theorem minStreamCheckScope (e : Loaded l a) : Scoped os.profile a.b (minStreamCheckLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1082)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1085)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def minStreamLog (b : Buffers) (n bound : Nat) :=
  if n ≤ bound then minStreamCheckLog b else minStreamCheckLog b ++
    [⟨b.entry+1087,3,[]⟩]

theorem minStreamScope (e : Loaded l a) (n bound : Nat) :
    Scoped os.profile a.b (minStreamLog a.b n bound) := by
  unfold minStreamLog
  split
  · exact minStreamCheckScope e
  · exact (minStreamCheckScope e).append (.cons (e.geometry.observed (d := 1087)
      (by rw [size os];decide) (by decide) noAccess) .empty)

theorem minStream (e : Loaded l a) (src : CreditAt a s q 1082 n)
    (cap : s.regs.rax.toNat = bound) :
    ∃ t, Path engine os.profile a.b (minStreamLog a.b n bound) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 1090 (min n bound) := by
  have h := src.active
  have p0 : s.rip = a.b.entry+1082 := h.pc
  let u := inst1082 s
  have r0 := at_inst1082 e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u at r0
  rw [p0] at r0
  have p1 : u.rip = a.b.entry+1085 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1085 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,2,[]⟩] u (inst1085 u) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (minStreamCheckLog a.b) s (inst1085 u) := r0.append r1
  have test : Cc.ae.eval u.flags = decide (n ≤ bound) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rax s.regs.rdx s.flags) = _
    rw [unsignedCarry,cap,src.bytesLeft]
  rw [inst1085,test] at path
  unfold minStreamLog
  by_cases ok : n ≤ bound
  · have target : u.rip+2+3 = a.b.entry+1090 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1090) = true :=
      (e.executable _ (e.geometry.site (d := 1090) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos ok,target,Cpu.setRipChecked,canon,Nat.min_eq_left ok] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.sent,src.last,src.bytesLeft⟩
  · have target : u.rip+2 = a.b.entry+1087 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg ok,target,Nat.min_eq_right (by omega : bound ≤ n)] at path ⊢
    let v : Cpu := {u with rip := a.b.entry+1087}
    have tailPath := at_inst1087 (s := v) e h.frame h.live rfl
    change Path engine os.profile a.b [⟨a.b.entry+1087,3,[]⟩] v (inst1087 v) at tailPath
    have pc : v.rip+3 = a.b.entry+1090 := by
      change a.b.entry+1087+3 = _
      rw [BitVec.add_assoc];rfl
    exact ⟨_,path.append tailPath,rfl,⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.sent,src.last,cap⟩

def minConnCheckLog (b : Buffers) : List Event :=
  [⟨b.entry+1108,3,[]⟩,
   ⟨b.entry+1111,2,[]⟩]

theorem minConnCheckScope (e : Loaded l a) : Scoped os.profile a.b (minConnCheckLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1108)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1111)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def minConnLog (b : Buffers) (n bound : Nat) :=
  if n ≤ bound then minConnCheckLog b else minConnCheckLog b ++
    [⟨b.entry+1113,3,[]⟩]

theorem minConnScope (e : Loaded l a) (n bound : Nat) :
    Scoped os.profile a.b (minConnLog a.b n bound) := by
  unfold minConnLog
  split
  · exact minConnCheckScope e
  · exact (minConnCheckScope e).append (.cons (e.geometry.observed (d := 1113)
      (by rw [size os];decide) (by decide) noAccess) .empty)

theorem minConn (e : Loaded l a) (src : CreditAt a s q 1108 n)
    (cap : s.regs.rax.toNat = bound) :
    ∃ t, Path engine os.profile a.b (minConnLog a.b n bound) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 1116 (min n bound) := by
  have h := src.active
  have p0 : s.rip = a.b.entry+1108 := h.pc
  let u := inst1108 s
  have r0 := at_inst1108 e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u at r0
  rw [p0] at r0
  have p1 : u.rip = a.b.entry+1111 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1111 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,2,[]⟩] u (inst1111 u) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (minConnCheckLog a.b) s (inst1111 u) := r0.append r1
  have test : Cc.ae.eval u.flags = decide (n ≤ bound) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rax s.regs.rdx s.flags) = _
    rw [unsignedCarry,cap,src.bytesLeft]
  rw [inst1111,test] at path
  unfold minConnLog
  by_cases ok : n ≤ bound
  · have target : u.rip+2+3 = a.b.entry+1116 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1116) = true :=
      (e.executable _ (e.geometry.site (d := 1116) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos ok,target,Cpu.setRipChecked,canon,Nat.min_eq_left ok] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.sent,src.last,src.bytesLeft⟩
  · have target : u.rip+2 = a.b.entry+1113 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg ok,target,Nat.min_eq_right (by omega : bound ≤ n)] at path ⊢
    let v : Cpu := {u with rip := a.b.entry+1113}
    have tailPath := at_inst1113 (s := v) e h.frame h.live rfl
    change Path engine os.profile a.b [⟨a.b.entry+1113,3,[]⟩] v (inst1113 v) at tailPath
    have pc : v.rip+3 = a.b.entry+1116 := by
      change a.b.entry+1113+3 = _
      rw [BitVec.add_assoc];rfl
    exact ⟨_,path.append tailPath,rfl,⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.sent,src.last,cap⟩

end Quic.StreamOut.X86_64
