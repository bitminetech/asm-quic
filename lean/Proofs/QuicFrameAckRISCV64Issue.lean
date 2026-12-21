import Proofs.QuicFrameAckParsed
import Proofs.QuicFrameAckRISCV64ThroughEcn
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64PublishSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def issueLog (b : Buffers) : List Event :=
  [⟨address b.entry 438,fetchWidth (address b.entry 438) 438,[]⟩,
   ⟨address b.entry 440,fetchWidth (address b.entry 440) 440,[]⟩,
   ⟨address b.entry 444,fetchWidth (address b.entry 444) 444,[(.write,cell .linuxRV b 192,8)]⟩,
   ⟨address b.entry 448,fetchWidth (address b.entry 448) 448,[(.write,cell .linuxRV b 200,8)]⟩,
   ⟨address b.entry 452,fetchWidth (address b.entry 452) 452,[(.write,cell .linuxRV b 208,8)]⟩,
   ⟨address b.entry 456,fetchWidth (address b.entry 456) 456,[(.read,workAt b 88,8)]⟩,
   ⟨address b.entry 460,fetchWidth (address b.entry 460) 460,[(.write,cell .linuxRV b 216,8)]⟩,
   ⟨address b.entry 464,fetchWidth (address b.entry 464) 464,[]⟩,
   ⟨address b.entry 466,fetchWidth (address b.entry 466) 466,[]⟩]

theorem issueScope (e : Loaded l a) : Scoped .linuxRV a.b (issueLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 438)
    (by change 438 + _ ≤ 536;have := (fw 438).2;omega) (fw 438).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 440)
    (by change 440 + _ ≤ 536;have := (fw 440).2;omega) (fw 440).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 444)
    (by change 444 + _ ≤ 536;have := (fw 444).2;omega) (fw 444).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 192,8)) (.inr (.inr (.inr (g.frameWord (off := 192) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by change 448 + _ ≤ 536;have := (fw 448).2;omega) (fw 448).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 200,8)) (.inr (.inr (.inr (g.frameWord (off := 200) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 452)
    (by change 452 + _ ≤ 536;have := (fw 452).2;omega) (fw 452).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 208,8)) (.inr (.inr (.inr (g.frameWord (off := 208) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 456)
    (by change 456 + _ ≤ 536;have := (fw 456).2;omega) (fw 456).1 (singleAccess
      (x := (.read,workAt a.b 88,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 88) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 460)
    (by change 460 + _ ≤ 536;have := (fw 460).2;omega) (fw 460).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 216,8)) (.inr (.inr (.inr (g.frameWord (off := 216) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 464)
    (by change 464 + _ ≤ 536;have := (fw 464).2;omega) (fw 464).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 466)
    (by change 466 + _ ≤ 536;have := (fw 466).2;omega) (fw 466).1 noAccess) ?_
  exact .empty

theorem issue (e : Loaded l a) {x : Packet} {delay prior : Nat}
    {rs : List Range} {wire : Wire} {u0 : RAMMachine}
    (h : Publish l a x delay prior rs wire u0) :
    ∃ t, Path engine .linuxRV a.b (issueLog a.b) u0 t ∧
      Active l a x.q t 468 ∧
      Working .linuxRV a.b (bytes a a.initial) (bytes a t)
        (ackWords .linuxRV a.b (parsed x delay rs) ++ loopSlots a 0 prior rs.length)
        (rows (parsed x delay rs).ranges.reverse ++ retained x delay) ∧
      HasWord t 18 (pointer a.b x wire) ∧
      HasWord t 10 (a.b.arena) ∧
      HasWord t 11 (cell .linuxRV a.b (ackAt .linuxRV)) ∧
      HasWord t 12 (a.b.work+128) := by
  have g := e.geometry
  have act := h.active
  have bank := h.bank
  have p0 := act.atSite
  have offset : ackAt .linuxRV = 192 := by rfl
  have conn : a.b.connection-a.b.arena = BitVec.ofNat 64 a.b.conn := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  rw [offset]
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 2) (dst := 11) (by decide +kernel)
    (inst438 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.sp 192 rfl
  let u1 := regStep l.actualEntry 438 u0 11 (cell .linuxRV a.b 192)
  change At (a := a) l u1 440 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 438,
    fetchWidth (address l.actualEntry 438) 438,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 11 (cell .linuxRV a.b 192) := word_set (validReg _ (by decide)) _
  have val1 : HasWord u1 9 (a.b.connection) := by
    apply HasWord.regKeep _ (by decide)
    exact act.connection
  have arena1 : HasWord u1 25 (a.b.arena) := by
    apply HasWord.regKeep _ (by decide)
    exact act.arena
  obtain ⟨mv1,p2⟩ := one_sub e p1 (lhs := 9) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst440 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ val1 arena1 rfl
  rw [conn] at mv1 p2
  let u2 := regStep l.actualEntry 440 u1 5 (BitVec.ofNat 64 a.b.conn)
  change At (a := a) l u2 444 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 440,
    fetchWidth (address l.actualEntry 440) 440,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (BitVec.ofNat 64 a.b.conn) := word_set (validReg _ (by decide)) _
  have ptr2 : HasWord u2 11 (cell .linuxRV a.b 192) := by
    apply HasWord.regKeep _ (by decide)
    exact h1
  have val2 : HasWord u2 5 (BitVec.ofNat 64 a.b.conn) := by
    exact h2
  have ok2 := wordSlot (a := a) g (d := 192) (by decide) (by decide)
  have at2 : cell .linuxRV a.b 192 + 0 = cell .linuxRV a.b 192 := by
    unfold cell;rw [BitVec.add_assoc];rfl
  let u3 := storeStep l.actualEntry 444 u2 (a.physical (cell .linuxRV a.b 192)) 8
    ((BitVec.ofNat 64 a.b.conn).setWidth (8*8))
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 11) (src := 5) (by decide +kernel)
    (inst444 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 192) ptr2 val2 0 rfl at2 ok2.1 ok2.1.2.1
  have mem2 := slot_store (off := 444) (w := BitVec.ofNat 64 a.b.conn) (s := u2) e ok2
  have b0 := bank.stackWrite g (i := 192) (by decide)
    (by simp [loopSlots,held,saved]) mem2
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 444,
    fetchWidth (address l.actualEntry 444) 444,[(.write,reg u2 .x11,8)]⟩] u2 u3 at r2
  have loc2 : reg u2 .x11 = cell .linuxRV a.b 192 := by
    have eq : u2.regs.get? .x11 = some (cell .linuxRV a.b 192) := ptr2
    simp [reg,eq]
  rw [← e.located.entry,loc2] at r2
  have ptr3 : HasWord u3 11 (cell .linuxRV a.b 192) := by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact h1
  have val3 : HasWord u3 20 (x.q.space) := by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact act.space
  have ok3 := wordSlot (a := a) g (d := 200) (by decide) (by decide)
  have at3 : cell .linuxRV a.b 192 + 8 = cell .linuxRV a.b 200 := by
    unfold cell;rw [BitVec.add_assoc];rfl
  let u4 := storeStep l.actualEntry 448 u3 (a.physical (cell .linuxRV a.b 200)) 8
    ((x.q.space).setWidth (8*8))
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 11) (src := 20) (by decide +kernel)
    (inst448 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 200) ptr3 val3 8 rfl at3 ok3.1 ok3.1.2.1
  have mem3 := slot_store (off := 448) (w := x.q.space) (s := u3) e ok3
  have b1 := b0.stackWrite g (i := 200) (by decide)
    (by simp [loopSlots,held,saved]) mem3
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 448,
    fetchWidth (address l.actualEntry 448) 448,[(.write,reg u3 .x11+8,8)]⟩] u3 u4 at r3
  have loc3 : reg u3 .x11 = cell .linuxRV a.b 192 := by
    have eq : u3.regs.get? .x11 = some (cell .linuxRV a.b 192) := ptr3
    simp [reg,eq]
  rw [← e.located.entry,loc3,at3] at r3
  have ptr4 : HasWord u4 11 (cell .linuxRV a.b 192) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact h1
  have val4 : HasWord u4 24 (BitVec.ofNat 64 rs.length) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact h.count
  have ok4 := wordSlot (a := a) g (d := 208) (by decide) (by decide)
  have at4 : cell .linuxRV a.b 192 + 16 = cell .linuxRV a.b 208 := by
    unfold cell;rw [BitVec.add_assoc];rfl
  let u5 := storeStep l.actualEntry 452 u4 (a.physical (cell .linuxRV a.b 208)) 8
    ((BitVec.ofNat 64 rs.length).setWidth (8*8))
  obtain ⟨mv4,p5⟩ := one_store8 e p4 (base := 11) (src := 24) (by decide +kernel)
    (inst452 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 208) ptr4 val4 16 rfl at4 ok4.1 ok4.1.2.1
  have mem4 := slot_store (off := 452) (w := BitVec.ofNat 64 rs.length) (s := u4) e ok4
  have b2 := b1.stackWrite g (i := 208) (by decide)
    (by simp [loopSlots,held,saved]) mem4
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 452,
    fetchWidth (address l.actualEntry 452) 452,[(.write,reg u4 .x11+16,8)]⟩] u4 u5 at r4
  have loc4 : reg u4 .x11 = cell .linuxRV a.b 192 := by
    have eq : u4.regs.get? .x11 = some (cell .linuxRV a.b 192) := ptr4
    simp [reg,eq]
  rw [← e.located.entry,loc4,at4] at r4
  have work5 : HasWord u5 26 (a.b.work) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact act.work
  have top : wordAt (bytes a u5) (workAt a.b 88) = BitVec.ofNat 64 (delayMicros delay x.exponent.toNat) :=
    b2.work.value 88 _ (by simp [retained])
  have rd : canRead a.b (workAt a.b 88) 8 :=
    ⟨by decide,g.workAligned (d := 88) (by decide) (by decide),(.inr (.inr (.inr (.inl (g.workHit (d := 88) (by decide) (by decide))))))⟩
  have load : mappedBytes (mapping a u5) (workAt a.b 88) 8 = (BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)) :=
    (mappedWord (g.workFit (d := 88) (by decide)) rfl).trans top
  obtain ⟨mv5,p6⟩ := one_load8 e (s := u5) (off := 456) p5 (src := 26) (dst := 5) (by decide +kernel)
    (inst456 u5 (e.controls _ p5.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ work5 88 rfl (workAt a.b 88) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [load] at mv5 p6
  let u6 := regStep l.actualEntry 456 u5 5 (BitVec.ofNat 64 (delayMicros delay x.exponent.toNat))
  change At (a := a) l u6 460 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 456,
    fetchWidth (address l.actualEntry 456) 456,[(.read,reg u5 .x26+88,8)]⟩] u5 u6 at r5
  have loc : reg u5 .x26 = a.b.work := by
    have eq : u5.regs.get? .x26 = some a.b.work := work5
    simp [reg,eq]
  rw [← e.located.entry,loc] at r5
  have h6 : HasWord u6 5 (BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)) := word_set (validReg _ (by decide)) _
  have ptr6 : HasWord u6 11 (cell .linuxRV a.b 192) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact h1
  have val6 : HasWord u6 5 (BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)) := by
    exact h6
  have ok6 := wordSlot (a := a) g (d := 216) (by decide) (by decide)
  have at6 : cell .linuxRV a.b 192 + 24 = cell .linuxRV a.b 216 := by
    unfold cell;rw [BitVec.add_assoc];rfl
  let u7 := storeStep l.actualEntry 460 u6 (a.physical (cell .linuxRV a.b 216)) 8
    ((BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)).setWidth (8*8))
  obtain ⟨mv6,p7⟩ := one_store8 e p6 (base := 11) (src := 5) (by decide +kernel)
    (inst460 u6 (e.controls _ p6.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 216) ptr6 val6 24 rfl at6 ok6.1 ok6.1.2.1
  have mem6 := slot_store (off := 460) (w := BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)) (s := u6) e ok6
  have b3 := b2.stackWrite g (i := 216) (by decide)
    (by simp [loopSlots,held,saved]) mem6
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 460,
    fetchWidth (address l.actualEntry 460) 460,[(.write,reg u6 .x11+24,8)]⟩] u6 u7 at r6
  have loc6 : reg u6 .x11 = cell .linuxRV a.b 192 := by
    have eq : u6.regs.get? .x11 = some (cell .linuxRV a.b 192) := ptr6
    simp [reg,eq]
  rw [← e.located.entry,loc6,at6] at r6
  have val7 : HasWord u7 25 (a.b.arena) := by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact act.arena
  obtain ⟨mv7,p8⟩ := one_add e p7 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst464 u7 (e.controls _ p7.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl val7 rfl
  rw [show (0 : Address) + (a.b.arena) = a.b.arena by simp] at mv7 p8
  let u8 := regStep l.actualEntry 464 u7 10 (a.b.arena)
  change At (a := a) l u8 466 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 464,
    fetchWidth (address l.actualEntry 464) 464,[]⟩] u7 u8 at r7
  rw [← e.located.entry] at r7
  have h8 : HasWord u8 10 (a.b.arena) := word_set (validReg _ (by decide)) _
  have val8 : HasWord u8 21 (a.b.work+128) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact act.ranges
  obtain ⟨mv8,p9⟩ := one_add e p8 (lhs := 0) (rhs := 21) (dst := 12) (by decide +kernel)
    (inst466 u8 (e.controls _ p8.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl val8 rfl
  rw [show (0 : Address) + (a.b.work+128) = a.b.work+128 by simp] at mv8 p9
  let u9 := regStep l.actualEntry 466 u8 12 (a.b.work+128)
  change At (a := a) l u9 468 at p9
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 466,
    fetchWidth (address l.actualEntry 466) 466,[]⟩] u8 u9 at r8
  rw [← e.located.entry] at r8
  have h9 : HasWord u9 12 (a.b.work+128) := word_set (validReg _ (by decide)) _
  have ptr9 : HasWord u9 11 (cell .linuxRV a.b 192) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact h1
  refine ⟨_,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8)))))))),
    ⟨p9,?_,?_,?_,?_,?_,?_⟩,ackStorage offset b3,?_,h8.regKeep (by decide),ptr9,h9⟩
  all_goals
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  · exact act.ranges
  · exact h.cursor

end Quic.FrameAck.RISCV64
