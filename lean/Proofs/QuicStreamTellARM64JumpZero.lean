import Proofs.QuicStreamTellARM64TrimSites

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Move} {len i n : Nat}

def jumpZeroLog (b : Buffers) : List Event :=
  [⟨b.entry+524,4,[]⟩]

theorem jumpZeroScope (e : Loaded l a) : Scoped os.profile a.b (jumpZeroLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 524)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem jumpZero (e : Loaded l a) (act : Active a s 524) :
    ∃ t, Path engine os.profile a.b (jumpZeroLog a.b) s t ∧
      Active a t 1064 ∧ (bytes t.mem) = (bytes s.mem) := by
  have p0 : s.pc = a.b.entry+524 := act.pc
  have path := at_inst524 e act.frame act.live p0
  have addr : s.pc+540 = a.b.entry+1064 := by rw [p0,BitVec.add_assoc];rfl
  exact ⟨_,path,⟨act.frame,addr,act.sp,act.arena,act.actions,act.stream,act.connection,
    act.freed,act.live,act.vectors,act.platform⟩,rfl⟩

def compactLog (p : Profile) (b : Buffers) (q : Move) (len : Nat) :=
  shiftLog b q 0 len ++ (jumpZeroLog b ++ finishZeroLog p b)

theorem compactReturn (e : Loaded l a) (c : Children Arm64.State) (shift : Shift a.b q len)
    (pos : 0 < len) (act : Active a s 508)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (src : reg s 1 = q.src)
    (dst : reg s 0 = q.dst)
    (count : reg s 2 = BitVec.ofNat 64 len) :
    ∃ t, Route engine os.profile a.b c ((compactLog os.profile a.b q len).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ Unchanged os.profile a.b (copiedBytes q len m) (bytes t.mem) := by
  obtain ⟨u,run,next,after⟩ := compactBytes e shift pos act bank src dst count
  obtain ⟨v,jump,ready,same⟩ := jumpZero e next
  rw [← same] at after
  obtain ⟨t,tail,abi,ret,out⟩ := throughZero e c ready after
  rw [compactLog,List.map_append,List.map_append]
  exact ⟨t,(Route.block run (shiftScope e shift (Nat.zero_add _))).append
    ((Route.block jump (jumpZeroScope e)).append tail),abi,ret,out⟩

end Quic.StreamTell.ARM64
