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

def putCodeLog (b : Buffers) (record : Address) : List Event :=
  [⟨address b.entry 600,fetchWidth (address b.entry 600) 600,[(.read,b.stream+56,8)]⟩,
   ⟨address b.entry 604,fetchWidth (address b.entry 604) 604,[(.write,record+24,8)]⟩]

theorem putCodeScope (e : Loaded l a) (dst : inside a.b.list (record+24) 8) :
    Scoped .linuxRV a.b (putCodeLog a.b record) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 600)
    (by change 600 + _ ≤ 900;have := (fw 600).2;omega) (fw 600).1 (singleAccess
      (x := (.read,a.b.stream+56,8)) (show reads .linuxRV a.b (a.b.stream+56) 8 from .inl (g.streamRead (d := 56) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 604)
    (by change 604 + _ ≤ 900;have := (fw 604).2;omega) (fw 604).1 (singleAccess
      (x := (.write,record+24,8)) (show writes .linuxRV a.b (record+24) 8 from .inr (.inl dst)))) ?_
  exact .empty

theorem putCode (e : Loaded l a) (act : Active l a s 600)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (ptr : HeadReg s record) (dst : inside a.b.list (record+24) 8) (al : (record+24).toNat%8 = 0)
    (src0 : wordAt m (a.b.stream+56) = w) :
    ∃ t, Path engine .linuxRV a.b (putCodeLog a.b record) s t ∧
      Active l a t 608 ∧ Installed .linuxRV a.b (written m (record+24) w) (bytes a t) slots := by
  have g := e.geometry
  let u0 := s
  have rd56 := g.streamRead (d := 56) (n := 8) (by decide) (by decide)
  have orig56 := (sameWord g.state rd56 (bank.state g)).trans src0
  have p0 : At (a := a) l u0 600 := act.atSite
  have srcReg : HasWord u0 18 a.b.stream := act.stream
  have recReg : HasWord u0 19 record := ptr
  have addr0 : u0.regs.get? .x18 = some (a.b.stream) := srcReg
  have place0 : reg u0 .x18 = a.b.stream := by simp [reg,addr0]
  have fit0 : (a.b.stream+56).toNat+8 ≤ 2^64 := subvalid g.state rd56
  have val0 : mappedBytes (mapping a u0) (a.b.stream+56) 8 = w :=
    (mappedWord (a := a) (s := u0) fit0 rfl).trans orig56
  have align0 := g.streamAligned (d := 56) (by decide) (by decide)
  have read0 : canRead a.b (a.b.stream+56) 8 := ⟨by decide,align0,.inl rd56⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst600 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ srcReg 56 rfl
    (a.b.stream+56) rfl read0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 600 u0 5 (w)
  change At (a := a) l u1 604 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 600,
    fetchWidth (address l.actualEntry 600) 600,[(.read,reg u0 .x18+56,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 5 (w) := word_set (validReg _ (by decide)) _
  have target : HasWord u1 19 record := (recReg.regKeep (dst := 5) (by decide))
  have addr1 : u1.regs.get? .x19 = some (record) := target
  have place1 : reg u1 .x19 = record := by simp [reg,addr1]
  have write1 : canWrite a.b (record+24) 8 := ⟨by decide,al,.inr (.inl dst)⟩
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 19) (src := 5) (by decide +kernel)
    (inst604 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (record+24) target h1 24 rfl rfl write1 al
  let u2 := storeStep l.actualEntry 604 u1 (a.physical (record+24)) 8 ((w).setWidth (8*8))
  change At (a := a) l u2 608 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 604,
    fetchWidth (address l.actualEntry 604) 604,[(.write,reg u1 .x19+24,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,place1] at r1
  have mem2 : bytes a u2 = written (bytes a u1) (record+24) (w) :=
    slot_store (off := 604) (s := u1) e ⟨write1,subvalid g.list dst⟩
  have writtenList := bank.writeList g dst mem2
  have keep (j : Nat) (val : Address) (h : HasWord s j val) (ok : xreg j ≠ xreg 5) :
      HasWord u2 j val := ((h.regKeep (dst := 5) ok).storeKeep)
  exact ⟨u2,r0.append (r1),
    ⟨p2,keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,writtenList⟩

end Quic.StreamTell.RISCV64
