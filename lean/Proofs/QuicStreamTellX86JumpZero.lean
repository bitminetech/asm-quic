import Proofs.QuicStreamTellX86TrimSites

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Move} {len i n : Nat}

def jumpZeroLog (b : Buffers) : List Event :=
  [⟨b.entry+517,3,[]⟩,
   ⟨b.entry+520,5,[]⟩]

theorem jumpZeroScope (e : Loaded l a) : Scoped os.profile a.b (jumpZeroLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 517)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 520)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem jumpZero (e : Loaded l a) (act : Active a s 517) :
    ∃ t, Path engine os.profile a.b (jumpZeroLog a.b) s t ∧
      Active a t 1125 ∧ (bytes t.mem) = (bytes s.mem) := by
  have p0 : s.rip = a.b.entry+517 := act.pc
  have r0 := at_inst517 e act.frame act.live p0
  let u := inst517 s
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u at r0
  rw [p0] at r0
  have p1 : u.rip = a.b.entry+520 := by change s.rip+3 = _;rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst520 (s := u) e act.frame act.live p1
  change Path engine os.profile a.b [⟨u.rip,5,[]⟩] u (inst520 u) at r1
  have canon : canonical (a.b.entry+1125) = true :=
    (e.executable _ (e.geometry.site (d := 1125) (by rw [size os];decide))).2
  have addr : u.rip+5+600 = a.b.entry+1125 := by rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst520,addr,Cpu.setRipChecked,if_pos canon,p1] at r1
  exact ⟨_,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
    act.live,act.direction,act.ambient⟩,rfl⟩

def compactLog (p : Profile) (b : Buffers) (q : Move) (len : Nat) :=
  shiftLog b q 0 len ++ (jumpZeroLog b ++ finishZeroLog p b)

theorem compactReturn (e : Loaded l a) (c : Children Cpu) (shift : Shift a.b q len)
    (pos : 0 < len) (act : Active a s 515)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (src : s.regs.rsi = q.src)
    (dst : s.regs.rdi = q.dst)
    (count : s.regs.rcx = BitVec.ofNat 64 len) :
    ∃ t, Route engine os.profile a.b c ((compactLog os.profile a.b q len).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧ Unchanged os.profile a.b (copiedBytes q len m) (bytes t.mem) := by
  obtain ⟨u,run,next,after⟩ := compactBytes e shift pos act bank src dst count
  obtain ⟨v,jump,ready,same⟩ := jumpZero e next
  rw [← same] at after
  obtain ⟨t,tail,abi,ret,out⟩ := throughZero e c ready after
  rw [compactLog,List.map_append,List.map_append]
  exact ⟨t,(Route.block run (shiftScope e shift (Nat.zero_add _))).append
    ((Route.block jump (jumpZeroScope e)).append tail),abi,ret,out⟩

end Quic.StreamTell.X86_64
