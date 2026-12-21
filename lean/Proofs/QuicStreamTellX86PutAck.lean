import Proofs.QuicStreamTellX86LateEndSites
import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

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

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Cpu}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.StreamFree.Registered (written)
variable {record w v : Address}

def putAckLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+940,4,[(.read,b.stream+112,8)]⟩,
   ⟨b.entry+944,3,[]⟩,
   ⟨b.entry+947,7,[(.read,b.stream+344,8)]⟩,
   ⟨b.entry+954,5,[(.write,record+24,8)]⟩,
   ⟨b.entry+959,7,[(.write,b.stream+344,8)]⟩]

theorem putAckScope (e : Loaded l a) (dst : inside a.b.list (record+24) 8) :
    Scoped os.profile a.b (putAckLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 940)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+112,8)) (show reads os.profile a.b (a.b.stream+112) 8 from .inl (g.streamRead (d := 112) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 944)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 947)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+344,8)) (show reads os.profile a.b (a.b.stream+344) 8 from .inl (g.streamRead (d := 344) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 954)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (show writes os.profile a.b (record+24) 8 from .inr (.inl dst)))) ?_
  refine Scoped.cons (g.observed (d := 959)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.stream+344,8)) (show writes os.profile a.b (a.b.stream+344) 8 from .inl (g.streamRead (d := 344) (by decide) (by decide))))) ?_
  exact .empty

theorem putAck (e : Loaded l a) (act : Active a s 940)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (ptr : HeadReg s record) (dst : inside a.b.list (record+24) 8)
    (src0 : wordAt m (a.b.stream+112) = w)
    (src1 : wordAt m (a.b.stream+344) = v) :
    ∃ t, Path engine os.profile a.b (putAckLog a.b record) s t ∧
      Active a t 966 ∧ Installed os.profile a.b (written (written m (record+24) (w-v)) (a.b.stream+344) w) (bytes t.mem) slots := by
  have g := e.geometry
  let u0 := s
  have rd112 := g.streamRead (d := 112) (n := 8) (by decide) (by decide)
  have orig112 := (sameWord g.state rd112 (bank.state g)).trans src0
  have rd344 := g.streamRead (d := 344) (n := 8) (by decide) (by decide)
  have orig344 := (sameWord g.state rd344 (bank.state g)).trans src1
  have p0 : u0.rip = a.b.entry+940 := act.pc
  have stream : s.regs.rbp = a.b.stream := act.stream
  have recordEq : s.regs.r12 = record := ptr
  have val112 : s.mem.readSize .q (s.regs.rbp+112) = w := by
    rw [stream,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.stream+112).toNat+8 ≤ 2^64 from subvalid g.state rd112)]
    exact orig112
  have val344 : s.mem.readSize .q (s.regs.rbp+344) = v := by
    rw [stream,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.stream+344).toNat+8 ≤ 2^64 from subvalid g.state rd344)]
    exact orig344
  have r0 := at_inst940 (s := u0) e act.frame act.live p0
  let u1 := inst940 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbp+112,8)]⟩] u0 u1 at r0
  rw [p0,stream] at r0
  have p1 : u1.rip = a.b.entry+944 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst944 (s := u1) e act.frame act.live p1
  let u2 := inst944 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+947 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst947 (s := u2) e act.frame act.live p2
  let u3 := inst947 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,7,[(.read,s.regs.rbp+344,8)]⟩] u2 u3 at r2
  rw [p2,stream] at r2
  have p3 : u3.rip = a.b.entry+954 := by
    change u2.rip+7 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst954 (s := u3) e act.frame act.live p3
  let u4 := inst954 u3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.write,s.regs.r12+24,8)]⟩] u3 u4 at r3
  rw [p3,recordEq] at r3
  have p4 : u4.rip = a.b.entry+959 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨frame3,store3⟩ := store_at e act.frame (t := u4) (w := (w-v))
    (.inr (.inl dst)) (by rw [← recordEq, ← val112,← val344];rfl)
  have bank3 := bank.writeList g dst store3
  have r4 := at_inst959 (s := u4) e frame3 act.live p4
  let u5 := inst959 u4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,7,[(.write,s.regs.rbp+344,8)]⟩] u4 u5 at r4
  rw [p4,stream] at r4
  have p5 : u5.rip = a.b.entry+966 := by
    change u4.rip+7 = _
    rw [p4,BitVec.add_assoc];rfl
  obtain ⟨frame4,store4⟩ := store_at e frame3 (t := u5) (w := w)
    (.inl rd344) (by rw [← stream, ← val112];rfl)
  have bank4 := bank3.writeState g rd344 store4
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),
    ⟨frame4,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,bank4⟩

end Quic.StreamTell.X86_64
