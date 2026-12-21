import Proofs.QuicStreamTellRISCV64LateEndSites
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.StreamFree.Registered (written)
variable {record w v : Address}

def putAckLog (b : Buffers) (record : Address) : List Event :=
  [⟨address b.entry 698,fetchWidth (address b.entry 698) 698,[(.read,b.stream+112,8)]⟩,
   ⟨address b.entry 702,fetchWidth (address b.entry 702) 702,[(.read,b.stream+344,8)]⟩,
   ⟨address b.entry 706,fetchWidth (address b.entry 706) 706,[]⟩,
   ⟨address b.entry 710,fetchWidth (address b.entry 710) 710,[(.write,record+24,8)]⟩,
   ⟨address b.entry 714,fetchWidth (address b.entry 714) 714,[(.write,b.stream+344,8)]⟩]

theorem putAckScope (e : Loaded l a) (dst : inside a.b.list (record+24) 8) :
    Scoped .linuxRV a.b (putAckLog a.b record) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 698)
    (by change 698 + _ ≤ 900;have := (fw 698).2;omega) (fw 698).1 (singleAccess
      (x := (.read,a.b.stream+112,8)) (show reads .linuxRV a.b (a.b.stream+112) 8 from .inl (g.streamRead (d := 112) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 702)
    (by change 702 + _ ≤ 900;have := (fw 702).2;omega) (fw 702).1 (singleAccess
      (x := (.read,a.b.stream+344,8)) (show reads .linuxRV a.b (a.b.stream+344) 8 from .inl (g.streamRead (d := 344) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 706)
    (by change 706 + _ ≤ 900;have := (fw 706).2;omega) (fw 706).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 710)
    (by change 710 + _ ≤ 900;have := (fw 710).2;omega) (fw 710).1 (singleAccess
      (x := (.write,record+24,8)) (show writes .linuxRV a.b (record+24) 8 from .inr (.inl dst)))) ?_
  refine Scoped.cons (g.observed (d := 714)
    (by change 714 + _ ≤ 900;have := (fw 714).2;omega) (fw 714).1 (singleAccess
      (x := (.write,a.b.stream+344,8)) (show writes .linuxRV a.b (a.b.stream+344) 8 from .inl (g.streamRead (d := 344) (by decide) (by decide))))) ?_
  exact .empty

theorem putAck (e : Loaded l a) (act : Active l a s 698)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (ptr : HeadReg s record) (dst : inside a.b.list (record+24) 8) (al : (record+24).toNat%8 = 0)
    (src0 : wordAt m (a.b.stream+112) = w)
    (src1 : wordAt m (a.b.stream+344) = v) :
    ∃ t, Path engine .linuxRV a.b (putAckLog a.b record) s t ∧
      Active l a t 718 ∧ Installed .linuxRV a.b (written (written m (record+24) (w-v)) (a.b.stream+344) w) (bytes a t) slots := by
  have g := e.geometry
  let u0 := s
  have rd112 := g.streamRead (d := 112) (n := 8) (by decide) (by decide)
  have orig112 := (sameWord g.state rd112 (bank.state g)).trans src0
  have rd344 := g.streamRead (d := 344) (n := 8) (by decide) (by decide)
  have orig344 := (sameWord g.state rd344 (bank.state g)).trans src1
  have p0 : At (a := a) l u0 698 := act.atSite
  have srcReg : HasWord u0 18 a.b.stream := act.stream
  have recReg : HasWord u0 19 record := ptr
  have addr0 : u0.regs.get? .x18 = some (a.b.stream) := srcReg
  have place0 : reg u0 .x18 = a.b.stream := by simp [reg,addr0]
  have fit0 : (a.b.stream+112).toNat+8 ≤ 2^64 := subvalid g.state rd112
  have val0 : mappedBytes (mapping a u0) (a.b.stream+112) 8 = w :=
    (mappedWord (a := a) (s := u0) fit0 rfl).trans orig112
  have align0 := g.streamAligned (d := 112) (by decide) (by decide)
  have read0 : canRead a.b (a.b.stream+112) 8 := ⟨by decide,align0,.inl rd112⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst698 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ srcReg 112 rfl
    (a.b.stream+112) rfl read0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 698 u0 5 (w)
  change At (a := a) l u1 702 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 698,
    fetchWidth (address l.actualEntry 698) 698,[(.read,reg u0 .x18+112,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 5 (w) := word_set (validReg _ (by decide)) _
  have base1 : HasWord u1 18 a.b.stream := srcReg.regKeep (by decide)
  have addr1 : u1.regs.get? .x18 = some (a.b.stream) := base1
  have place1 : reg u1 .x18 = a.b.stream := by simp [reg,addr1]
  have fit1 : (a.b.stream+344).toNat+8 ≤ 2^64 := subvalid g.state rd344
  have val1 : mappedBytes (mapping a u1) (a.b.stream+344) 8 = v :=
    (mappedWord (a := a) (s := u1) fit1 rfl).trans orig344
  have align1 := g.streamAligned (d := 344) (by decide) (by decide)
  have read1 : canRead a.b (a.b.stream+344) 8 := ⟨by decide,align1,.inl rd344⟩
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 18) (dst := 6) (by decide +kernel)
    (inst702 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ base1 344 rfl
    (a.b.stream+344) rfl read1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 702 u1 6 (v)
  change At (a := a) l u2 706 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 702,
    fetchWidth (address l.actualEntry 702) 702,[(.read,reg u1 .x18+344,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,place1] at r1
  have h2 : HasWord u2 6 (v) := word_set (validReg _ (by decide)) _
  have ack : HasWord u2 5 w := h1.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_sub e p2 (lhs := 5) (rhs := 6) (dst := 6) (by decide +kernel)
    (inst706 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ack h2 rfl
  let u3 := regStep l.actualEntry 706 u2 6 (w-v)
  change At (a := a) l u3 710 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 706,
    fetchWidth (address l.actualEntry 706) 706,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 6 (w-v) := word_set (validReg _ (by decide)) _
  have target : HasWord u3 19 record := (((recReg.regKeep (dst := 5) (by decide)).regKeep (dst := 6) (by decide)).regKeep (dst := 6) (by decide))
  have addr3 : u3.regs.get? .x19 = some (record) := target
  have place3 : reg u3 .x19 = record := by simp [reg,addr3]
  have write3 : canWrite a.b (record+24) 8 := ⟨by decide,al,.inr (.inl dst)⟩
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 19) (src := 6) (by decide +kernel)
    (inst710 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (record+24) target h3 24 rfl rfl write3 al
  let u4 := storeStep l.actualEntry 710 u3 (a.physical (record+24)) 8 ((w-v).setWidth (8*8))
  change At (a := a) l u4 714 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 710,
    fetchWidth (address l.actualEntry 710) 710,[(.write,reg u3 .x19+24,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,place3] at r3
  have mem4 : bytes a u4 = written (bytes a u3) (record+24) (w-v) :=
    slot_store (off := 710) (s := u3) e ⟨write3,subvalid g.list dst⟩
  have writtenList := bank.writeList g dst mem4
  have stream : HasWord u4 18 a.b.stream := ((((srcReg.regKeep (dst := 5) (by decide)).regKeep (dst := 6) (by decide)).regKeep (dst := 6) (by decide)).storeKeep)
  have acked : HasWord u4 5 w := (ack.regKeep (dst := 6) (by decide)).storeKeep
  have addr4 : u4.regs.get? .x18 = some (a.b.stream) := stream
  have place4 : reg u4 .x18 = a.b.stream := by simp [reg,addr4]
  have write4 : canWrite a.b (a.b.stream+344) 8 := ⟨by decide,align1,.inl rd344⟩
  obtain ⟨mv4,p5⟩ := one_store8 e p4 (base := 18) (src := 5) (by decide +kernel)
    (inst714 u4 (e.controls _ p4.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.stream+344) stream acked 344 rfl rfl write4 align1
  let u5 := storeStep l.actualEntry 714 u4 (a.physical (a.b.stream+344)) 8 ((w).setWidth (8*8))
  change At (a := a) l u5 718 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 714,
    fetchWidth (address l.actualEntry 714) 714,[(.write,reg u4 .x18+344,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,place4] at r4
  have mem5 : bytes a u5 = written (bytes a u4) (a.b.stream+344) (w) :=
    slot_store (off := 714) (s := u4) e ⟨write4,subvalid g.state rd344⟩
  have finalBank := writtenList.writeState g rd344 mem5
  have keep (j : Nat) (val : Address) (h : HasWord s j val) (ok : xreg j ≠ xreg 5 ∧ xreg j ≠ xreg 6) :
      HasWord u5 j val := (((((h.regKeep (dst := 5) ok.1).regKeep (dst := 6) ok.2).regKeep (dst := 6) ok.2).storeKeep).storeKeep)
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),
    ⟨p5,keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,finalBank⟩

end Quic.StreamTell.RISCV64
