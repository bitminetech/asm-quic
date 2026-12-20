import Proofs.QuicAppFramesRISCV64VisitSites
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {x : Slot} {m : Bytes} {n : Nat} {next id : Address}

def visitLog (b : Buffers) (x : Slot) : List Event :=
  [⟨address b.entry 662,fetchWidth (address b.entry 662) 662,[(.read,cell .linuxRV b 184,8)]⟩,
   ⟨address b.entry 664,fetchWidth (address b.entry 664) 664,[]⟩,
   ⟨address b.entry 666,fetchWidth (address b.entry 666) 666,[(.read,b.stream x.index+24,8)]⟩,
   ⟨address b.entry 670,fetchWidth (address b.entry 670) 670,[(.read,b.stream x.index+32,8)]⟩,
   ⟨address b.entry 674,fetchWidth (address b.entry 674) 674,[]⟩,
   ⟨address b.entry 676,fetchWidth (address b.entry 676) 676,[]⟩]

theorem visit (e : Loaded l a) (hx : x ∈ a.b.slots)
    (h : Active l a s 662 n)
    (bank : Installed .linuxRV a.b m (bytes a s)
      ((184,BitVec.ofNat 64 (a.b.streamOffset x.index)) :: dataSlots a))
    (link : wordAt m (a.b.stream x.index + 24) = next)
    (field : wordAt m (a.b.stream x.index + 32) = id) :
    ∃ t, Path engine .linuxRV a.b (visitLog a.b x) s t ∧
      Active l a t (if id = 0xffffffffffffffff then 640 else 680) n ∧
      Installed .linuxRV a.b m (bytes a t) (dataSlots a) ∧
      HasWord t 22 next ∧ HasWord t 10 (a.b.stream x.index) ∧
      Scoped .linuxRV a.b (visitLog a.b x) := by
  have g := e.geometry
  have hit : (184,BitVec.ofNat 64 (a.b.streamOffset x.index)) ∈
      (184,BitVec.ofNat 64 (a.b.streamOffset x.index)) :: dataSlots a := List.mem_cons_self
  have scope : Scoped .linuxRV a.b (visitLog a.b x) := by
    have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
      unfold fetchWidth;split <;> decide
    refine Scoped.cons (g.observed (d := 662)
      (by change 662 + _ ≤ 774;have := (fw 662).2;omega) (fw 662).1 (singleAccess (x := (.read,cell .linuxRV a.b 184,8)) (bank.cellRead g hit))) ?_
    refine Scoped.cons (g.observed (d := 664)
      (by change 664 + _ ≤ 774;have := (fw 664).2;omega) (fw 664).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 666)
      (by change 666 + _ ≤ 774;have := (fw 666).2;omega) (fw 666).1 (singleAccess (x := (.read,a.b.stream x.index+24,8)) (show reads .linuxRV a.b _ 8 from .inl (g.streamRead hx (i := 24) (by decide))))) ?_
    refine Scoped.cons (g.observed (d := 670)
      (by change 670 + _ ≤ 774;have := (fw 670).2;omega) (fw 670).1 (singleAccess (x := (.read,a.b.stream x.index+32,8)) (show reads .linuxRV a.b _ 8 from .inl (g.streamRead hx (i := 32) (by decide))))) ?_
    refine Scoped.cons (g.observed (d := 674)
      (by change 674 + _ ≤ 774;have := (fw 674).2;omega) (fw 674).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 676)
      (by change 676 + _ ≤ 774;have := (fw 676).2;omega) (fw 676).1 noAccess) ?_
    exact .empty
  have load24 : wordAt (bytes a s) (a.b.stream x.index+24) = next :=
    (sameWord g.state (g.streamRead hx (i := 24) (by decide)) (fun _ => bank.state g)).trans link
  have load32 : wordAt (bytes a s) (a.b.stream x.index+32) = id :=
    (sameWord g.state (g.streamRead hx (i := 32) (by decide)) (fun _ => bank.state g)).trans field
  have slotRead (d : Nat) (fit : d+8 ≤ 352) (aligned : d%8 = 0) :
      canRead a.b (a.b.stream x.index+BitVec.ofNat 64 d) 8 := by
    refine ⟨by decide,?_,.inl (g.streamRead hx fit)⟩
    have pos : (a.b.stream x.index+BitVec.ofNat 64 d).toNat = (a.b.stream x.index).toNat + d :=
      offset_nat (g.slot hx) fit (by decide)
    obtain ⟨count,_,_,eq,_⟩ := g.table
    rw [pos,g.streamNat hx,Buffers.streamOffset,eq,StreamAt.tableOffset]
    have := g.aligned a.b.arena (by simp)
    omega
  have spAccess : canRead a.b (cell .linuxRV a.b 184) 8 :=
    ⟨by decide,(bank.aligned _ _ hit).2.2,bank.cellRead g hit⟩
  have data : mappedBytes (mapping a s) (cell .linuxRV a.b 184) 8 =
      BitVec.ofNat 64 (a.b.streamOffset x.index) :=
    (mappedWord (bank.cellValid g hit) rfl).trans (bank.value _ _ hit)
  obtain ⟨r0,p1⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst662 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 184 rfl (cell .linuxRV a.b 184) rfl spAccess
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 662 s 10 (BitVec.ofNat 64 (a.b.streamOffset x.index))
  change At (a := a) l u1 664 at p1
  have a1 : Active l a u1 664 n := h.regNext p1 (by decide)
  have arg : HasWord u1 10 (BitVec.ofNat 64 (a.b.streamOffset x.index)) := word_set (validReg _ (by decide)) _
  have path0 := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 662,fetchWidth (address l.actualEntry 662) 662,
    [(.read,reg s .x2+184,8)]⟩] s u1 at path0
  rw [reg2 h.sp] at path0
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 10) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst664 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ arg a1.arena rfl
  rw [BitVec.add_comm (BitVec.ofNat 64 (a.b.streamOffset x.index)) a.b.arena] at r1 p2
  let u2 := regStep l.actualEntry 664 u1 10 (a.b.stream x.index)
  change At (a := a) l u2 666 at p2
  have a2 : Active l a u2 666 n := a1.regNext p2 (by decide)
  have ptr2 : HasWord u2 10 (a.b.stream x.index) := word_set (validReg _ (by decide)) _
  have access24 := slotRead 24 (by decide) (by decide)
  have access32 := slotRead 32 (by decide) (by decide)
  have valid24 : (a.b.stream x.index+24).toNat+8 ≤ 2^64 :=
    subvalid g.state (g.streamRead hx (i := 24) (by decide))
  have valid32 : (a.b.stream x.index+32).toNat+8 ≤ 2^64 :=
    subvalid g.state (g.streamRead hx (i := 32) (by decide))
  have data24 : mappedBytes (mapping a u2) (a.b.stream x.index+24) 8 = next :=
    (mappedWord valid24 rfl).trans load24
  obtain ⟨r2,p3⟩ := one_load8 e p2 (src := 10) (dst := 22) (by decide +kernel)
    (inst666 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ ptr2 24 rfl (a.b.stream x.index+24) rfl access24
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data24] at r2 p3
  let u3 := regStep l.actualEntry 666 u2 22 next
  change At (a := a) l u3 670 at p3
  have a3 : Active l a u3 670 n := ⟨p3,a2.sp.regKeep (by decide),a2.arena.regKeep (by decide),
    a2.packet.regKeep (by decide),a2.connection.regKeep (by decide),a2.cursor.regKeep (by decide),
    a2.limit.regKeep (by decide),a2.report.regKeep (by decide),a2.space.regKeep (by decide),
    a2.start.regKeep (by decide)⟩
  have ptr3 : HasWord u3 10 (a.b.stream x.index) := ptr2.regKeep (by decide)
  have next3 : HasWord u3 22 next := word_set (validReg _ (by decide)) _
  have data32 : mappedBytes (mapping a u3) (a.b.stream x.index+32) 8 = id :=
    (mappedWord valid32 rfl).trans load32
  obtain ⟨r3,p4⟩ := one_load8 e p3 (src := 10) (dst := 5) (by decide +kernel)
    (inst670 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ ptr3 32 rfl (a.b.stream x.index+32) rfl access32
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data32] at r3 p4
  let u4 := regStep l.actualEntry 670 u3 5 id
  change At (a := a) l u4 674 at p4
  have a4 : Active l a u4 674 n := a3.regNext p4 (by decide)
  have id4 : HasWord u4 5 id := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 0) (dst := 6) (by decide +kernel)
    (inst674 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0xffffffffffffffff rfl
  let u5 := regStep l.actualEntry 674 u4 6 0xffffffffffffffff
  change At (a := a) l u5 676 at p5
  have a5 : Active l a u5 676 n := a4.regNext p5 (by decide)
  have id5 : HasWord u5 5 id := id4.regKeep (by decide)
  have next5 : HasWord u5 22 next := (next3.regKeep (by decide)).regKeep (by decide)
  have ptr5 : HasWord u5 10 (a.b.stream x.index) := (ptr3.regKeep (by decide)).regKeep (by decide)
  have minus : HasWord u5 6 0xffffffffffffffff := word_set (validReg _ (by decide)) _
  have branch := one_branch e p5 (lhs := 5) (rhs := 6) (target := 640) (by decide +kernel)
    (inst676 u5 (e.controls _ p5.frame).2.2) .eq 8156 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) id5 minus rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path2 := r2.path
  have path3 := r3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 666,fetchWidth (address l.actualEntry 666) 666,
    [(.read,reg u2 .x10+24,8)]⟩] u2 u3 at path2
  change Path engine .linuxRV a.b [⟨address l.actualEntry 670,fetchWidth (address l.actualEntry 670) 670,
    [(.read,reg u3 .x10+32,8)]⟩] u3 u4 at path3
  have addr2 : reg u2 .x10 = a.b.stream x.index := by
    have value : u2.regs.get? .x10 = some (a.b.stream x.index) := ptr2
    simp [reg,value]
  have addr3 : reg u3 .x10 = a.b.stream x.index := by
    have value : u3.regs.get? .x10 = some (a.b.stream x.index) := ptr3
    simp [reg,value]
  rw [addr2] at path2
  rw [addr3] at path3
  have prefixRun := path0.append (r1.path.append (path2.append (path3.append r4.path)))
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds id 0xffffffffffffffff =
      decide (id = 0xffffffffffffffff) := by rfl
  simp only [test] at branch
  by_cases take : id = 0xffffffffffffffff
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    refine ⟨_,?_,a5.jumpNext branch.2,bank.tail,jump_keeps next5 (by decide) (by decide),
      jump_keeps ptr5 (by decide) (by decide),scope⟩
    rw [visitLog,e.located.entry]
    exact prefixRun.append branch.1.path
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    refine ⟨_,?_,a5.skipNext branch.2,bank.tail,skip_keeps next5 (by decide) (by decide),
      skip_keeps ptr5 (by decide) (by decide),scope⟩
    rw [visitLog,e.located.entry]
    exact prefixRun.append branch.1.path

end Quic.AppFrames.RISCV64
