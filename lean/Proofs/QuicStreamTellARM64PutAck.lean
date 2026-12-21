import Proofs.QuicStreamTellARM64LateEndSites
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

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

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.StreamFree.Registered (written)
variable {record w v : Address}

def putAckLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+904,4,[(.read,b.stream+112,8)]⟩,
   ⟨b.entry+908,4,[(.read,b.stream+344,8)]⟩,
   ⟨b.entry+912,4,[]⟩,
   ⟨b.entry+916,4,[(.write,record+24,8)]⟩,
   ⟨b.entry+920,4,[(.write,b.stream+344,8)]⟩]

theorem putAckScope (e : Loaded l a) (dst : inside a.b.list (record+24) 8) :
    Scoped os.profile a.b (putAckLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 904)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+112,8)) (show reads os.profile a.b (a.b.stream+112) 8 from .inl (g.streamRead (d := 112) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 908)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+344,8)) (show reads os.profile a.b (a.b.stream+344) 8 from .inl (g.streamRead (d := 344) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 912)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 916)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (show writes os.profile a.b (record+24) 8 from .inr (.inl dst)))) ?_
  refine Scoped.cons (g.observed (d := 920)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.stream+344,8)) (show writes os.profile a.b (a.b.stream+344) 8 from .inl (g.streamRead (d := 344) (by decide) (by decide))))) ?_
  exact .empty

theorem putAck (e : Loaded l a) (act : Active a s 904)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (ptr : HeadReg s record) (dst : inside a.b.list (record+24) 8)
    (src0 : wordAt m (a.b.stream+112) = w)
    (src1 : wordAt m (a.b.stream+344) = v) :
    ∃ t, Path engine os.profile a.b (putAckLog a.b record) s t ∧
      Active a t 924 ∧ Installed os.profile a.b (written (written m (record+24) (w-v)) (a.b.stream+344) w) (bytes t.mem) slots := by
  have g := e.geometry
  let u0 := s
  have rd112 := g.streamRead (d := 112) (n := 8) (by decide) (by decide)
  have orig112 := (sameWord g.state rd112 (bank.state g)).trans src0
  have rd344 := g.streamRead (d := 344) (n := 8) (by decide) (by decide)
  have orig344 := (sameWord g.state rd344 (bank.state g)).trans src1
  have p0 : u0.pc = a.b.entry+904 := act.pc
  have stream : reg s 20 = a.b.stream := act.stream
  have recordEq : reg s 21 = record := ptr
  have val112 : s.mem.read64 (reg s 20+112) = w := by
    rw [stream,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.stream+112).toNat+8 ≤ 2^64 from subvalid g.state rd112)]
    exact orig112
  have val344 : s.mem.read64 (reg s 20+344) = v := by
    rw [stream,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.stream+344).toNat+8 ≤ 2^64 from subvalid g.state rd344)]
    exact orig344
  have perm0 : u0.mem.canRead (reg s 20+112) 8 = true := act.frame.read e _ _ (by rw [stream];exact (.inl rd112))
  have r0 := at_inst904 (s := u0) e act.frame act.live p0 perm0
  let u1 := inst904 u0
  change Path engine os.profile a.b [⟨a.b.entry+904,4,[(.read,reg s 20+112,8)]⟩] u0 u1 at r0
  rw [stream] at r0
  have p1 : u1.pc = a.b.entry+908 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have perm1 : u1.mem.canRead (reg s 20+344) 8 = true := act.frame.read e _ _ (by rw [stream];exact (.inl rd344))
  have r1 := at_inst908 (s := u1) e act.frame act.live p1 perm1
  let u2 := inst908 u1
  change Path engine os.profile a.b [⟨a.b.entry+908,4,[(.read,reg s 20+344,8)]⟩] u1 u2 at r1
  rw [stream] at r1
  have p2 : u2.pc = a.b.entry+912 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst912 (s := u2) e act.frame act.live p2
  let u3 := inst912 u2
  change Path engine os.profile a.b [⟨a.b.entry+912,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+916 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have perm3 : u3.mem.canWrite (reg s 21+24) 8 = true := act.frame.write e _ _ (by rw [recordEq];exact (.inr (.inl dst)))
  have r3 := at_inst916 (s := u3) e act.frame act.live p3 perm3
  let u4 := inst916 u3
  change Path engine os.profile a.b [⟨a.b.entry+916,4,[(.write,reg s 21+24,8)]⟩] u3 u4 at r3
  rw [recordEq] at r3
  have p4 : u4.pc = a.b.entry+920 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨frame3,store3⟩ := store_at e act.frame (t := u4) (w := (w-v))
    (.inr (.inl dst)) (by rw [← recordEq, ← val112,← val344];rfl)
  have bank3 := bank.writeList g dst store3
  have perm4 : u4.mem.canWrite (reg s 20+344) 8 = true := frame3.write e _ _ (by rw [stream];exact (.inl rd344))
  have r4 := at_inst920 (s := u4) e frame3 act.live p4 perm4
  let u5 := inst920 u4
  change Path engine os.profile a.b [⟨a.b.entry+920,4,[(.write,reg s 20+344,8)]⟩] u4 u5 at r4
  rw [stream] at r4
  have p5 : u5.pc = a.b.entry+924 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  obtain ⟨frame4,store4⟩ := store_at e frame3 (t := u5) (w := w)
    (.inl rd344) (by rw [← stream, ← val112];rfl)
  have bank4 := bank3.writeState g rd344 store4
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),
    ⟨frame4,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,bank4⟩

end Quic.StreamTell.ARM64
