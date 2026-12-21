import Proofs.QuicStreamTellRISCV64CounterSites
import Proofs.QuicStreamTellCounters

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

def counterLog (b : Buffers) : List Event :=
  [⟨address b.entry 314,fetchWidth (address b.entry 314) 314,[(.read,b.stream+312,8)]⟩,
   ⟨address b.entry 318,fetchWidth (address b.entry 318) 318,[]⟩,
   ⟨address b.entry 320,fetchWidth (address b.entry 320) 320,[(.write,b.stream+312,8)]⟩,
   ⟨address b.entry 324,fetchWidth (address b.entry 324) 324,[]⟩,
   ⟨address b.entry 328,fetchWidth (address b.entry 328) 328,[(.read,b.connection+2144,8)]⟩,
   ⟨address b.entry 332,fetchWidth (address b.entry 332) 332,[]⟩,
   ⟨address b.entry 334,fetchWidth (address b.entry 334) 334,[]⟩,
   ⟨address b.entry 338,fetchWidth (address b.entry 338) 338,[(.write,b.connection+2144,8)]⟩]

theorem counterScope (e : Loaded l a) : Scoped .linuxRV a.b (counterLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 314)
    (by change 314 + _ ≤ 900;have := (fw 314).2;omega) (fw 314).1 (singleAccess
      (x := (.read,a.b.stream+312,8)) (show reads .linuxRV a.b (a.b.stream+312) 8 from .inl (g.streamRead (d := 312) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 318)
    (by change 318 + _ ≤ 900;have := (fw 318).2;omega) (fw 318).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by change 320 + _ ≤ 900;have := (fw 320).2;omega) (fw 320).1 (singleAccess
      (x := (.write,a.b.stream+312,8)) (show writes .linuxRV a.b (a.b.stream+312) 8 from .inl (g.streamRead (d := 312) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 324)
    (by change 324 + _ ≤ 900;have := (fw 324).2;omega) (fw 324).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by change 328 + _ ≤ 900;have := (fw 328).2;omega) (fw 328).1 (singleAccess
      (x := (.read,a.b.connection+2144,8)) (show reads .linuxRV a.b (a.b.connection+2144) 8 from .inl (g.connRead (d := 2144) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by change 332 + _ ≤ 900;have := (fw 332).2;omega) (fw 332).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 334)
    (by change 334 + _ ≤ 900;have := (fw 334).2;omega) (fw 334).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 338)
    (by change 338 + _ ≤ 900;have := (fw 338).2;omega) (fw 338).1 (singleAccess
      (x := (.write,a.b.connection+2144,8)) (show writes .linuxRV a.b (a.b.connection+2144) 8 from .inl (g.connRead (d := 2144) (by decide) (by decide))))) ?_
  exact .empty

variable {u v ptr off : Address}
open Quic.StreamFree.Registered (written)

def Amount (t : RAMMachine) (n : Nat) := Selected t n

theorem bump (e : Loaded l a) (act : Active l a s (callOffset .moveData + 4))
    (bank : Installed .linuxRV a.b m (bytes a s) (copySlots a n))
    (head : HeadReg s off) (base : BlockReg s ptr) (selected : Selected s n)
    (cursor : wordAt m (a.b.stream+312) = u)
    (consumed : wordAt m (a.b.connection+2144) = v) :
    ∃ t, Path engine .linuxRV a.b (counterLog a.b) s t ∧
      Active l a t 342 ∧
      Installed .linuxRV a.b (counters a.b m u v n) (bytes a t) (copySlots a n) ∧
      HeadReg t off ∧ BlockReg t ptr ∧ Amount t n := by
  have g := e.geometry
  have rd := g.streamRead (d := 312) (n := 8) (by decide) (by decide)
  have cd := g.connRead (d := 2144) (n := 8) (by decide) (by decide)
  have word := (sameWord g.state rd (bank.state g)).trans cursor
  let u0 := s
  have p0 : At (a := a) l u0 314 := act.atSite
  have num : HasWord u0 22 (BitVec.ofNat 64 n) := selected
  have cursorReg : HasWord u0 18 a.b.stream := act.stream
  have addr0 : u0.regs.get? .x18 = some (a.b.stream) := cursorReg
  have place0 : reg u0 .x18 = a.b.stream := by simp [reg,addr0]
  have fit0 : (a.b.stream+312).toNat+8 ≤ 2^64 := subvalid g.state rd
  have val0 := (mappedWord (a := a) (s := u0) fit0 rfl).trans word
  have align0 := g.streamAligned (d := 312) (by decide) (by decide)
  have read0 : canRead a.b (a.b.stream+312) 8 := ⟨by decide,align0,.inl rd⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst314 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ cursorReg 312 rfl
    (a.b.stream+312) rfl read0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 314 u0 5 u
  change At (a := a) l u1 318 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 314,
    fetchWidth (address l.actualEntry 314) 314,[(.read,reg u0 .x18+312,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 5 u := word_set (validReg _ (by decide)) _
  have n1 : HasWord u1 22 (BitVec.ofNat 64 n) :=
    num.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 5) (rhs := 22) (dst := 5) (by decide +kernel)
    (inst318 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 n1 rfl
  let u2 := regStep l.actualEntry 318 u1 5 (u+BitVec.ofNat 64 n)
  change At (a := a) l u2 320 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 318,
    fetchWidth (address l.actualEntry 318) 318,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (u+BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have cursorReg2 : HasWord u2 18 a.b.stream := (cursorReg.regKeep (by decide)).regKeep (by decide)
  have addr2 : u2.regs.get? .x18 = some (a.b.stream) := cursorReg2
  have place2 : reg u2 .x18 = a.b.stream := by simp [reg,addr2]
  have write2 : canWrite a.b (a.b.stream+312) 8 := ⟨by decide,align0,.inl rd⟩
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 18) (src := 5) (by decide +kernel)
    (inst320 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.stream+312) cursorReg2 h2 312 rfl rfl write2 align0
  let u3 := storeStep l.actualEntry 320 u2 (a.physical (a.b.stream+312)) 8 ((u+BitVec.ofNat 64 n).setWidth (8*8))
  change At (a := a) l u3 324 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 320,
    fetchWidth (address l.actualEntry 320) 320,[(.write,reg u2 .x18+312,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,place2] at r2
  have mem3 : bytes a u3 = written (bytes a u0) (a.b.stream+312) (u+BitVec.ofNat 64 n) :=
    slot_store (off := 320) (s := u2) e ⟨write2,fit0⟩
  have after := bank.writeState g rd mem3
  have keep3 (i : Nat) (w : Address) (h : HasWord s i w) (ok : xreg i ≠ xreg 5) :
      HasWord u3 i w := ((h.regKeep ok).regKeep ok).storeKeep
  clear_value u3
  have c3 := keep3 _ _ act.connection (by decide)
  have eq : a.b.connection+2047+97 = a.b.connection+2144 := by rw [BitVec.add_assoc];rfl
  have word2 := (sameWord g.state cd (after.state g)).trans ((connAfterCursor g _).trans consumed)
  obtain ⟨mv3,p4⟩ := one_addi e (off := 324) p3 (src := 9) (dst := 31) (by decide +kernel)
    (inst324 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c3 2047 rfl
  let u4 := regStep l.actualEntry 324 u3 31 (a.b.connection+2047)
  change At (a := a) l u4 328 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 324,
    fetchWidth (address l.actualEntry 324) 324,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have addr4 : u4.regs.get? .x31 = some (a.b.connection+2047) := h4
  have place4 : reg u4 .x31 = a.b.connection+2047 := by simp [reg,addr4]
  have fit4 : (a.b.connection+2144).toNat+8 ≤ 2^64 := subvalid g.state cd
  have val4 := (mappedWord (a := a) (s := u4) fit4 rfl).trans word2
  have align4 := g.connAligned (d := 2144) (by decide) (by decide)
  have read4 : canRead a.b (a.b.connection+2144) 8 := ⟨by decide,align4,.inl cd⟩
  obtain ⟨mv4,p5⟩ := one_load8 e p4 (src := 31) (dst := 5) (by decide +kernel)
    (inst328 u4 (e.controls _ p4.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h4 97 rfl
    (a.b.connection+2144) eq read4 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val4] at mv4 p5
  let u5 := regStep l.actualEntry 328 u4 5 v
  change At (a := a) l u5 332 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 328,
    fetchWidth (address l.actualEntry 328) 328,[(.read,reg u4 .x31+97,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,place4,eq] at r4
  have h5 : HasWord u5 5 v := word_set (validReg _ (by decide)) _
  have n5 : HasWord u5 22 (BitVec.ofNat 64 n) :=
    ((keep3 _ _ num (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨mv5,p6⟩ := one_add e p5 (lhs := 5) (rhs := 22) (dst := 5) (by decide +kernel)
    (inst332 u5 (e.controls _ p5.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h5 n5 rfl
  let u6 := regStep l.actualEntry 332 u5 5 (v+BitVec.ofNat 64 n)
  change At (a := a) l u6 334 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 332,
    fetchWidth (address l.actualEntry 332) 332,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have h6 : HasWord u6 5 (v+BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have c6 : HasWord u6 9 a.b.connection := ((c3.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨mv6,p7⟩ := one_addi e (off := 334) p6 (src := 9) (dst := 31) (by decide +kernel)
    (inst334 u6 (e.controls _ p6.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c6 2047 rfl
  let u7 := regStep l.actualEntry 334 u6 31 (a.b.connection+2047)
  change At (a := a) l u7 338 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 334,
    fetchWidth (address l.actualEntry 334) 334,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have h7 : HasWord u7 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have sum : HasWord u7 5 (v+BitVec.ofNat 64 n) := h6.regKeep (by decide)
  have addr7 : u7.regs.get? .x31 = some (a.b.connection+2047) := h7
  have place7 : reg u7 .x31 = a.b.connection+2047 := by simp [reg,addr7]
  have write7 : canWrite a.b (a.b.connection+2144) 8 := ⟨by decide,align4,.inl cd⟩
  obtain ⟨mv7,p8⟩ := one_store8 e p7 (base := 31) (src := 5) (by decide +kernel)
    (inst338 u7 (e.controls _ p7.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.connection+2144) h7 sum 97 rfl eq write7 align4
  let u8 := storeStep l.actualEntry 338 u7 (a.physical (a.b.connection+2144)) 8 ((v+BitVec.ofNat 64 n).setWidth (8*8))
  change At (a := a) l u8 342 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 338,
    fetchWidth (address l.actualEntry 338) 338,[(.write,reg u7 .x31+97,8)]⟩] u7 u8 at r7
  rw [← e.located.entry,place7,eq] at r7
  have mem8 : bytes a u8 = written (bytes a u3) (a.b.connection+2144) (v+BitVec.ofNat 64 n) :=
    slot_store (off := 338) (s := u7) e ⟨write7,fit4⟩
  have result := after.writeState g cd mem8
  have keep (i : Nat) (w : Address) (h : HasWord s i w) (ok : xreg i ≠ xreg 5)
      (t : xreg i ≠ xreg 31) : HasWord u8 i w :=
    (((((keep3 _ _ h ok).regKeep t).regKeep ok).regKeep ok).regKeep t).storeKeep
  exact ⟨u8,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append r7)))))),
    ⟨p8,keep _ _ act.sp (by decide) (by decide),
      keep _ _ act.arena (by decide) (by decide),
      keep _ _ act.actions (by decide) (by decide),
      keep _ _ act.stream (by decide) (by decide),
      keep _ _ act.connection (by decide) (by decide),
      keep _ _ act.freed (by decide) (by decide)⟩,
    result,keep 19 _ head (by decide) (by decide),keep 20 _ base (by decide) (by decide),
    keep 22 _ num (by decide) (by decide)⟩

end Quic.StreamTell.RISCV64
