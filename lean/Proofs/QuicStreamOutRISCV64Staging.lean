import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Selected

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}

variable {tag : Address}

structure Staging (l : Load .linuxRV) (a : Invocation) (m : Bytes) (q : Quic.StreamOut.State)
    (job : Transfer) (sel : Selector) (tag : Address) (s : RAMMachine) (off : Nat)
    (slots : List (Nat × Address)) : Prop where
  active : Active l a s off q.wire.length
  bank : Installed .linuxRV a.b m (bytes a s) slots
  tagValue : HasWord s 22 sel.word

def stageStreamLog (b : Buffers) : List Event :=
  [⟨address b.entry 878,fetchWidth (address b.entry 878) 878,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 880,fetchWidth (address b.entry 880) 880,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 882,fetchWidth (address b.entry 882) 882,[(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 884,fetchWidth (address b.entry 884) 884,[(.write,cell .linuxRV b 136,8)]⟩]

theorem stageStream (e : Loaded l a)
    (src : Selected l a m q job sel s)
    (data : DataView .linuxRV a.b (bytes a a.initial) m q) :
    ∃ tag t, Path engine .linuxRV a.b (stageStreamLog a.b) s t ∧
      Staging l a m q job sel tag t 886 ((136,a.b.q.slot.toBitVec.setWidth 64)::(128,BitVec.ofNat 64 job.count)::(120,finWord job.fin)::(112,BitVec.ofNat 64 job.offset)::stagedSlots a tag) ∧
      Scoped .linuxRV a.b (stageStreamLog a.b) := by
  have h0 := src.active
  have g := e.geometry
  have bank := src.bank
  have p0 : At (a := a) l s 878 := h0.atSite
  have tag0 := src.tag
  have slot0 := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 10) (by decide +kernel)
    (inst878 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) h0.sp src.offset 112 rfl rfl slot0.1 slot0.1.2.1
  let u1 := storeStep l.actualEntry 878 s (a.physical (cell .linuxRV a.b 112)) 8
    ((BitVec.ofNat 64 job.offset : Address).setWidth (8*8))
  change At (a := a) l u1 880 at p1
  have h1 : Active l a u1 880 q.wire.length := h0.storeNext p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 878,fetchWidth (address l.actualEntry 878) 878,
    [(.write,reg s .x2+112,8)]⟩] s u1 at r0
  rw [reg2 h0.sp] at r0
  have mem0 := slot_store (off := 878) (w := BitVec.ofNat 64 job.offset) (s := s) e slot0
  have b1 := bank.push (i := 112) g (by decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem0
  have tag1 : HasWord u1 22 sel.word := tag0.storeKeep
  have slot1 := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 11) (by decide +kernel)
    (inst880 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 120) h1.sp src.fin.storeKeep 120 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 880 u1 (a.physical (cell .linuxRV a.b 120)) 8
    ((finWord job.fin : Address).setWidth (8*8))
  change At (a := a) l u2 882 at p2
  have h2 : Active l a u2 882 q.wire.length := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 880,fetchWidth (address l.actualEntry 880) 880,
    [(.write,reg u1 .x2+120,8)]⟩] u1 u2 at r1
  rw [reg2 h1.sp] at r1
  have mem1 := slot_store (off := 880) (w := finWord job.fin) (s := u1) e slot1
  have b2 := b1.push (i := 120) g (by decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem1
  have tag2 : HasWord u2 22 sel.word := tag1.storeKeep
  have slot2 := wordSlot g (d := 128) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 12) (by decide +kernel)
    (inst882 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 128) h2.sp src.count.storeKeep.storeKeep 128 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 882 u2 (a.physical (cell .linuxRV a.b 128)) 8
    ((BitVec.ofNat 64 job.count : Address).setWidth (8*8))
  change At (a := a) l u3 884 at p3
  have h3 : Active l a u3 884 q.wire.length := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 882,fetchWidth (address l.actualEntry 882) 882,
    [(.write,reg u2 .x2+128,8)]⟩] u2 u3 at r2
  rw [reg2 h2.sp] at r2
  have mem2 := slot_store (off := 882) (w := BitVec.ofNat 64 job.count) (s := u2) e slot2
  have b3 := b2.push (i := 128) g (by decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem2
  have tag3 : HasWord u3 22 sel.word := tag2.storeKeep
  have slot3 := wordSlot g (d := 136) (by decide) (by decide)
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 23) (by decide +kernel)
    (inst884 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 136) h3.sp h3.slot 136 rfl rfl slot3.1 slot3.1.2.1
  let u4 := storeStep l.actualEntry 884 u3 (a.physical (cell .linuxRV a.b 136)) 8
    ((a.b.q.slot.toBitVec.setWidth 64 : Address).setWidth (8*8))
  change At (a := a) l u4 886 at p4
  have h4 : Active l a u4 886 q.wire.length := h3.storeNext p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 884,fetchWidth (address l.actualEntry 884) 884,
    [(.write,reg u3 .x2+136,8)]⟩] u3 u4 at r3
  rw [reg2 h3.sp] at r3
  have mem3 := slot_store (off := 884) (w := a.b.q.slot.toBitVec.setWidth 64) (s := u3) e slot3
  have b4 := b3.push (i := 136) g (by decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem3
  have tag4 : HasWord u4 22 sel.word := tag3.storeKeep
  refine ⟨sel.word,u4,?_,⟨h4,b4,tag4⟩,?_⟩
  · rw [stageStreamLog,e.located.entry]
    exact r0.append (r1.append (r2.append (r3)))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 878)
    (by change 878 + _ ≤ 1040;have := (fw 878).2;omega) (fw 878).1 (singleAccess (x := (.write,cell .linuxRV a.b 112,8)) slot0.1.2.2)) ?_
  refine Scoped.cons (g.observed (d := 880)
    (by change 880 + _ ≤ 1040;have := (fw 880).2;omega) (fw 880).1 (singleAccess (x := (.write,cell .linuxRV a.b 120,8)) slot1.1.2.2)) ?_
  refine Scoped.cons (g.observed (d := 882)
    (by change 882 + _ ≤ 1040;have := (fw 882).2;omega) (fw 882).1 (singleAccess (x := (.write,cell .linuxRV a.b 128,8)) slot2.1.2.2)) ?_
  refine Scoped.cons (g.observed (d := 884)
    (by change 884 + _ ≤ 1040;have := (fw 884).2;omega) (fw 884).1 (singleAccess (x := (.write,cell .linuxRV a.b 136,8)) slot3.1.2.2)) ?_
  exact .empty

def stageConnectionLog (b : Buffers) : List Event :=
  [⟨address b.entry 886,fetchWidth (address b.entry 886) 886,[]⟩,
   ⟨address b.entry 890,fetchWidth (address b.entry 890) 890,[(.write,cell .linuxRV b 144,8)]⟩,
   ⟨address b.entry 892,fetchWidth (address b.entry 892) 892,[(.read,b.request+16,8)]⟩,
   ⟨address b.entry 896,fetchWidth (address b.entry 896) 896,[(.write,cell .linuxRV b 152,8)]⟩]

theorem stageConnection (e : Loaded l a)
    (src : Staging l a m q job sel tag s 886 ((136,a.b.q.slot.toBitVec.setWidth 64)::(128,BitVec.ofNat 64 job.count)::(120,finWord job.fin)::(112,BitVec.ofNat 64 job.offset)::stagedSlots a tag))
    (data : DataView .linuxRV a.b (bytes a a.initial) m q) :
    ∃ t, Path engine .linuxRV a.b (stageConnectionLog a.b) s t ∧
      Staging l a m q job sel tag t 898 ((152,a.b.gate.spaceFlags.toBitVec)::(144,BitVec.ofNat 64 a.b.connOffset)::(136,a.b.q.slot.toBitVec.setWidth 64)::(128,BitVec.ofNat 64 job.count)::(120,finWord job.fin)::(112,BitVec.ofNat 64 job.offset)::stagedSlots a tag) ∧
      Scoped .linuxRV a.b (stageConnectionLog a.b) := by
  have h4 := src.active
  have g := e.geometry
  have bank := src.bank
  have p4 : At (a := a) l s 886 := h4.atSite
  have tag4 := src.tagValue
  obtain ⟨r4,p5⟩ := one_sub e p4 (lhs := 9) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst886 s (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h4.connection h4.arena rfl
  rw [connDelta] at r4 p5
  let u5 := regStep l.actualEntry 886 s 5 (BitVec.ofNat 64 a.b.connOffset)
  change At (a := a) l u5 890 at p5
  have h5 : Active l a u5 890 q.wire.length := h4.regNext p5 (by decide)
  have value4 : HasWord u5 5 (BitVec.ofNat 64 a.b.connOffset) := word_set (validReg _ (by decide)) _
  have tag5 : HasWord u5 22 sel.word := tag4.regKeep (by decide)
  have slot5 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv5,p6⟩ := one_store8 e p5 (base := 2) (src := 5) (by decide +kernel)
    (inst890 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h5.sp value4 144 rfl rfl slot5.1 slot5.1.2.1
  let u6 := storeStep l.actualEntry 890 u5 (a.physical (cell .linuxRV a.b 144)) 8
    ((BitVec.ofNat 64 a.b.connOffset : Address).setWidth (8*8))
  change At (a := a) l u6 892 at p6
  have h6 : Active l a u6 892 q.wire.length := h5.storeNext p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 890,fetchWidth (address l.actualEntry 890) 890,
    [(.write,reg u5 .x2+144,8)]⟩] u5 u6 at r5
  rw [reg2 h5.sp] at r5
  have mem5 := slot_store (off := 890) (w := BitVec.ofNat 64 a.b.connOffset) (s := u5) e slot5
  have b5 := bank.push (i := 144) g (by decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem5
  have tag6 : HasWord u6 22 sel.word := tag5.storeKeep
  have rd : canRead a.b (a.b.request+16) 8 :=
    ⟨by decide,g.requestAligned (d := 16) (by decide) (by decide),
      .inr (.inl (g.requestRead (d := 16) (by decide)))⟩
  have load : mappedBytes (mapping a u6) (a.b.request+16) 8 = a.b.gate.spaceFlags.toBitVec :=
    g.spaceValue (fun _ ok => mappedWord ok rfl) (current := fun v => mappedBytes (mapping a u6) v 8)
      (fun _ ok => mappedWord ok rfl) e.fields data b5
  obtain ⟨mv6,p7⟩ := one_load8 e p6 (src := 24) (dst := 5) (by decide +kernel)
    (inst892 u6 (e.controls _ p6.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h6.space
    0 rfl (a.b.request+16) (by change a.b.request+16+0 = _;simp) rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [load] at mv6 p7
  have r6 := mv6.path
  let u7 := regStep l.actualEntry 892 u6 5 (a.b.gate.spaceFlags.toBitVec)
  change At (a := a) l u7 896 at p7
  have h7 : Active l a u7 896 q.wire.length := h6.regNext p7 (by decide)
  have value6 : HasWord u7 5 (a.b.gate.spaceFlags.toBitVec) := word_set (validReg _ (by decide)) _
  change Path engine .linuxRV a.b [⟨address l.actualEntry 892,fetchWidth (address l.actualEntry 892) 892,
    [(.read,reg u6 .x24,8)]⟩] u6 u7 at r6
  have readAddr : reg u6 .x24 = a.b.request+16 := by
    have ptr : u6.regs.get? .x24 = some (a.b.request+16) := h6.space
    simp [reg,ptr]
  rw [readAddr] at r6
  have tag7 : HasWord u7 22 sel.word := tag6.regKeep (by decide)
  have slot7 := wordSlot g (d := 152) (by decide) (by decide)
  obtain ⟨mv7,p8⟩ := one_store8 e p7 (base := 2) (src := 5) (by decide +kernel)
    (inst896 u7 (e.controls _ p7.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 152) h7.sp value6 152 rfl rfl slot7.1 slot7.1.2.1
  let u8 := storeStep l.actualEntry 896 u7 (a.physical (cell .linuxRV a.b 152)) 8
    ((a.b.gate.spaceFlags.toBitVec : Address).setWidth (8*8))
  change At (a := a) l u8 898 at p8
  have h8 : Active l a u8 898 q.wire.length := h7.storeNext p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 896,fetchWidth (address l.actualEntry 896) 896,
    [(.write,reg u7 .x2+152,8)]⟩] u7 u8 at r7
  rw [reg2 h7.sp] at r7
  have mem7 := slot_store (off := 896) (w := a.b.gate.spaceFlags.toBitVec) (s := u7) e slot7
  have b6 := b5.push (i := 152) g (by decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem7
  have tag8 : HasWord u8 22 sel.word := tag7.storeKeep
  refine ⟨u8,?_,⟨h8,b6,tag8⟩,?_⟩
  · rw [stageConnectionLog,e.located.entry]
    exact r4.path.append (r5.append (r6.append (r7)))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 886)
    (by change 886 + _ ≤ 1040;have := (fw 886).2;omega) (fw 886).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 890)
    (by change 890 + _ ≤ 1040;have := (fw 890).2;omega) (fw 890).1 (singleAccess (x := (.write,cell .linuxRV a.b 144,8)) slot5.1.2.2)) ?_
  refine Scoped.cons (g.observed (d := 892)
    (by change 892 + _ ≤ 1040;have := (fw 892).2;omega) (fw 892).1 (singleAccess (x := (.read,a.b.request+16,8)) rd.2.2)) ?_
  refine Scoped.cons (g.observed (d := 896)
    (by change 896 + _ ≤ 1040;have := (fw 896).2;omega) (fw 896).1 (singleAccess (x := (.write,cell .linuxRV a.b 152,8)) slot7.1.2.2)) ?_
  exact .empty

def stageCapacityLog (b : Buffers) : List Event :=
  [⟨address b.entry 898,fetchWidth (address b.entry 898) 898,[]⟩,
   ⟨address b.entry 902,fetchWidth (address b.entry 902) 902,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 904,fetchWidth (address b.entry 904) 904,[]⟩,
   ⟨address b.entry 908,fetchWidth (address b.entry 908) 908,[(.write,cell .linuxRV b 168,8)]⟩]

theorem stageCapacity (e : Loaded l a)
    (src : Staging l a m q job sel tag s 898 ((152,a.b.gate.spaceFlags.toBitVec)::(144,BitVec.ofNat 64 a.b.connOffset)::(136,a.b.q.slot.toBitVec.setWidth 64)::(128,BitVec.ofNat 64 job.count)::(120,finWord job.fin)::(112,BitVec.ofNat 64 job.offset)::stagedSlots a tag))
    (data : DataView .linuxRV a.b (bytes a a.initial) m q) :
    ∃ t, Path engine .linuxRV a.b (stageCapacityLog a.b) s t ∧
      Staging l a m q job sel tag t 910 (requestWords .linuxRV a.b q job ++ stagedSlots a tag) ∧
      Scoped .linuxRV a.b (stageCapacityLog a.b) := by
  have h8 := src.active
  have g := e.geometry
  have bank := src.bank
  have p8 : At (a := a) l s 898 := h8.atSite
  have tag8 := src.tagValue
  obtain ⟨r8,p9⟩ := one_sub e p8 (lhs := 20) (rhs := 19) (dst := 5) (by decide +kernel)
    (inst898 s (e.controls _ p8.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h8.limit h8.cursor rfl
  rw [roomSub data.within.room] at r8 p9
  let u9 := regStep l.actualEntry 898 s 5 (BitVec.ofNat 64 (q.room a.b.q))
  change At (a := a) l u9 902 at p9
  have h9 : Active l a u9 902 q.wire.length := h8.regNext p9 (by decide)
  have value8 : HasWord u9 5 (BitVec.ofNat 64 (q.room a.b.q)) := word_set (validReg _ (by decide)) _
  have tag9 : HasWord u9 22 sel.word := tag8.regKeep (by decide)
  have slot9 := wordSlot g (d := 160) (by decide) (by decide)
  obtain ⟨mv9,p10⟩ := one_store8 e p9 (base := 2) (src := 5) (by decide +kernel)
    (inst902 u9 (e.controls _ p9.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) h9.sp value8 160 rfl rfl slot9.1 slot9.1.2.1
  let u10 := storeStep l.actualEntry 902 u9 (a.physical (cell .linuxRV a.b 160)) 8
    ((BitVec.ofNat 64 (q.room a.b.q) : Address).setWidth (8*8))
  change At (a := a) l u10 904 at p10
  have h10 : Active l a u10 904 q.wire.length := h9.storeNext p10
  have r9 := mv9.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 902,fetchWidth (address l.actualEntry 902) 902,
    [(.write,reg u9 .x2+160,8)]⟩] u9 u10 at r9
  rw [reg2 h9.sp] at r9
  have mem9 := slot_store (off := 902) (w := BitVec.ofNat 64 (q.room a.b.q)) (s := u9) e slot9
  have b7 := bank.push (i := 160) g (by decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem9
  have tag10 : HasWord u10 22 sel.word := tag9.storeKeep
  obtain ⟨r10,p11⟩ := one_andi e p10 (src := 19) (dst := 5) (by decide +kernel)
    (inst904 u10 (e.controls _ p10.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h10.cursor 7 rfl
  rw [show sign_extend (m := 64) (7 : BitVec 12) = (7 : Address) from rfl,
    g.cursorLow] at r10 p11
  let u11 := regStep l.actualEntry 904 u10 5 (BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8))
  change At (a := a) l u11 908 at p11
  have h11 : Active l a u11 908 q.wire.length := h10.regNext p11 (by decide)
  have value10 : HasWord u11 5 (BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) := word_set (validReg _ (by decide)) _
  have tag11 : HasWord u11 22 sel.word := tag10.regKeep (by decide)
  have slot11 := wordSlot g (d := 168) (by decide) (by decide)
  obtain ⟨mv11,p12⟩ := one_store8 e p11 (base := 2) (src := 5) (by decide +kernel)
    (inst908 u11 (e.controls _ p11.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 168) h11.sp value10 168 rfl rfl slot11.1 slot11.1.2.1
  let u12 := storeStep l.actualEntry 908 u11 (a.physical (cell .linuxRV a.b 168)) 8
    ((BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8) : Address).setWidth (8*8))
  change At (a := a) l u12 910 at p12
  have h12 : Active l a u12 910 q.wire.length := h11.storeNext p12
  have r11 := mv11.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 908,fetchWidth (address l.actualEntry 908) 908,
    [(.write,reg u11 .x2+168,8)]⟩] u11 u12 at r11
  rw [reg2 h11.sp] at r11
  have mem11 := slot_store (off := 908) (w := BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) (s := u11) e slot11
  have b8 := b7.push (i := 168) g (by decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem11
  have tag12 : HasWord u12 22 sel.word := tag11.storeKeep
  refine ⟨u12,?_,⟨h12,b8,tag12⟩,?_⟩
  · rw [stageCapacityLog,e.located.entry]
    exact r8.path.append (r9.append (r10.path.append (r11)))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 898)
    (by change 898 + _ ≤ 1040;have := (fw 898).2;omega) (fw 898).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 902)
    (by change 902 + _ ≤ 1040;have := (fw 902).2;omega) (fw 902).1 (singleAccess (x := (.write,cell .linuxRV a.b 160,8)) slot9.1.2.2)) ?_
  refine Scoped.cons (g.observed (d := 904)
    (by change 904 + _ ≤ 1040;have := (fw 904).2;omega) (fw 904).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 908)
    (by change 908 + _ ≤ 1040;have := (fw 908).2;omega) (fw 908).1 (singleAccess (x := (.write,cell .linuxRV a.b 168,8)) slot11.1.2.2)) ?_
  exact .empty

def stageArgumentsLog (b : Buffers) : List Event :=
  [⟨address b.entry 910,fetchWidth (address b.entry 910) 910,[]⟩,
   ⟨address b.entry 912,fetchWidth (address b.entry 912) 912,[]⟩,
   ⟨address b.entry 914,fetchWidth (address b.entry 914) 914,[]⟩,
   ⟨address b.entry 916,fetchWidth (address b.entry 916) 916,[]⟩,
   ⟨address b.entry 918,fetchWidth (address b.entry 918) 918,[]⟩,
   ⟨address b.entry 922,fetchWidth (address b.entry 922) 922,[]⟩]

theorem stageArguments (e : Loaded l a)
    (src : Staging l a m q job sel tag s 910 (requestWords .linuxRV a.b q job ++ stagedSlots a tag))
    (data : DataView .linuxRV a.b (bytes a a.initial) m q) :
    ∃ t, Path engine .linuxRV a.b (stageArgumentsLog a.b) s t ∧
      BeforeWriter l a m q job sel tag t ∧
      Scoped .linuxRV a.b (stageArgumentsLog a.b) := by
  have h12 := src.active
  have g := e.geometry
  have bank := src.bank
  have p12 : At (a := a) l s 910 := h12.atSite
  have tag12 := src.tagValue
  obtain ⟨r12,p13⟩ := one_add e p12 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst910 s (e.controls _ p12.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h12.arena rfl
  rw [show (0 : Address) + a.b.arena = a.b.arena by simp] at p13 r12
  let u13 := regStep l.actualEntry 910 s 10 (a.b.arena)
  change At (a := a) l u13 912 at p13
  have h13 : Active l a u13 912 q.wire.length := h12.regNext p13 (by decide)
  have value12 : HasWord u13 10 (a.b.arena) := word_set (validReg _ (by decide)) _
  have tag13 : HasWord u13 22 sel.word := tag12.regKeep (by decide)
  obtain ⟨r13,p14⟩ := one_add e p13 (lhs := 0) (rhs := 18) (dst := 11) (by decide +kernel)
    (inst912 u13 (e.controls _ p13.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h13.stream rfl
  rw [show (0 : Address) + a.b.stream = a.b.stream by simp] at p14 r13
  let u14 := regStep l.actualEntry 912 u13 11 (a.b.stream)
  change At (a := a) l u14 914 at p14
  have h14 : Active l a u14 914 q.wire.length := h13.regNext p14 (by decide)
  have value13 : HasWord u14 11 (a.b.stream) := word_set (validReg _ (by decide)) _
  have tag14 : HasWord u14 22 sel.word := tag13.regKeep (by decide)
  obtain ⟨r14,p15⟩ := one_addi e p14 (src := 2) (dst := 12) (by decide +kernel)
    (inst914 u14 (e.controls _ p14.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h14.sp 112 rfl
  let u15 := regStep l.actualEntry 914 u14 12 (localPtr .linuxRV a.b 0)
  change At (a := a) l u15 916 at p15
  have h15 : Active l a u15 916 q.wire.length := h14.regNext p15 (by decide)
  have value14 : HasWord u15 12 (localPtr .linuxRV a.b 0) := word_set (validReg _ (by decide)) _
  have tag15 : HasWord u15 22 sel.word := tag14.regKeep (by decide)
  obtain ⟨r15,p16⟩ := one_add e p15 (lhs := 0) (rhs := 21) (dst := 13) (by decide +kernel)
    (inst916 u15 (e.controls _ p15.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h15.packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at p16 r15
  let u16 := regStep l.actualEntry 916 u15 13 (a.b.packet)
  change At (a := a) l u16 918 at p16
  have h16 : Active l a u16 918 q.wire.length := h15.regNext p16 (by decide)
  have value15 : HasWord u16 13 (a.b.packet) := word_set (validReg _ (by decide)) _
  have tag16 : HasWord u16 22 sel.word := tag15.regKeep (by decide)
  obtain ⟨r16,p17⟩ := one_andi e p16 (src := 19) (dst := 14) (by decide +kernel)
    (inst918 u16 (e.controls _ p16.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h16.cursor 4088 rfl
  rw [show sign_extend (m := 64) (4088 : BitVec 12) = (-8 : Address) from rfl,
    g.cursorHigh] at r16 p17
  let u17 := regStep l.actualEntry 918 u16 14 (alignedOutput a.b q.wire.length)
  change At (a := a) l u17 922 at p17
  have h17 : Active l a u17 922 q.wire.length := h16.regNext p17 (by decide)
  have value16 : HasWord u17 14 (alignedOutput a.b q.wire.length) := word_set (validReg _ (by decide)) _
  have tag17 : HasWord u17 22 sel.word := tag16.regKeep (by decide)
  obtain ⟨r17,p18⟩ := one_addi e p17 (src := 2) (dst := 15) (by decide +kernel)
    (inst922 u17 (e.controls _ p17.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h17.sp 176 rfl
  let u18 := regStep l.actualEntry 922 u17 15 (localPtr .linuxRV a.b 64)
  change At (a := a) l u18 924 at p18
  have h18 : Active l a u18 924 q.wire.length := h17.regNext p18 (by decide)
  have value17 : HasWord u18 15 (localPtr .linuxRV a.b 64) := word_set (validReg _ (by decide)) _
  have tag18 : HasWord u18 22 sel.word := tag17.regKeep (by decide)
  refine ⟨u18,?_,⟨h18,bank,?_,?_,?_,?_,?_,value17,tag18⟩,?_⟩
  · rw [stageArgumentsLog,e.located.entry]
    exact r12.path.append (r13.path.append (r14.path.append (r15.path.append (r16.path.append (r17.path)))))
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    exact value12
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact value13
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    exact value14
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact value15
  · iterate 1 (apply HasWord.regKeep _ (by decide))
    exact value16
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 910)
    (by change 910 + _ ≤ 1040;have := (fw 910).2;omega) (fw 910).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 912)
    (by change 912 + _ ≤ 1040;have := (fw 912).2;omega) (fw 912).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 914)
    (by change 914 + _ ≤ 1040;have := (fw 914).2;omega) (fw 914).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 916)
    (by change 916 + _ ≤ 1040;have := (fw 916).2;omega) (fw 916).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 918)
    (by change 918 + _ ≤ 1040;have := (fw 918).2;omega) (fw 918).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 922)
    (by change 922 + _ ≤ 1040;have := (fw 922).2;omega) (fw 922).1 noAccess) ?_
  exact .empty

end Quic.StreamOut.RISCV64
