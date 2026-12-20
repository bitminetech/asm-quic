import Proofs.QuicAppFramesStage
import Proofs.QuicAppFramesRISCV64WriterSites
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


variable {m : Bytes} {job : Stream} {next : Address} {xs : List Slot}

structure BeforeWriter (l : Load .linuxRV) (a : Invocation) (m : Bytes) (q : Quic.AppFrames.State)
    (job : Stream) (next : Address) (s : RAMMachine) : Prop where
  active : Active l a s 722 q.wire.length
  bank : Installed .linuxRV a.b m (bytes a s) (requestWords .linuxRV a.b q job ++ (dataSlots a))
  arena : HasWord s 10 (a.b.arena)
  request : HasWord s 11 (localPtr .linuxRV a.b (writerOffset .linuxRV))
  packet : HasWord s 12 (a.b.packet)
  output : HasWord s 13 (alignedOutput a.b q.wire.length)
  report : HasWord s 14 (localPtr .linuxRV a.b (writerOffset .linuxRV + 40))
  link : HasWord s 22 (next)

def stageLog1 (b : Buffers) : List Event :=
  [⟨address b.entry 680,fetchWidth (address b.entry 680) 680,[]⟩,
   ⟨address b.entry 684,fetchWidth (address b.entry 684) 684,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 686,fetchWidth (address b.entry 686) 686,[]⟩,
   ⟨address b.entry 690,fetchWidth (address b.entry 690) 690,[(.write,cell .linuxRV b 120,8)]⟩]

theorem stageWriter1 (e : Loaded l a) (h : Active l a s 680 q.wire.length)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (link : HasWord s 22 (next))
    (ptr : HasWord s 10 (a.b.stream job.source.slot))
    :
    ∃ t, Path engine .linuxRV a.b (stageLog1 a.b) s t ∧
      Active l a t 692 q.wire.length ∧
      Installed .linuxRV a.b m (bytes a t) ((120,BitVec.ofNat 64 a.b.connOffset)::(112,BitVec.ofNat 64 (a.b.streamOffset job.source.slot))::dataSlots a) ∧
      HasWord t 22 next ∧ Scoped .linuxRV a.b (stageLog1 a.b) := by
  have g := e.geometry
  have h2 := h
  have p2 : At (a := a) l s 680 := h.atSite
  obtain ⟨r2,p3⟩ := one_sub e p2 (lhs := 10) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst680 s (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ptr h2.arena rfl
  rw [streamDelta] at r2 p3
  let u3 := regStep l.actualEntry 680 s 5 (BitVec.ofNat 64 (a.b.streamOffset job.source.slot))
  change At (a := a) l u3 684 at p3
  have h3 : Active l a u3 684 q.wire.length := h2.regNext p3 (by decide)
  have value2 : HasWord u3 5 (BitVec.ofNat 64 (a.b.streamOffset job.source.slot)) := word_set (validReg _ (by decide)) _
  have tag3 : HasWord u3 22 next := link.regKeep (by decide)
  have slot3 := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 5) (by decide +kernel)
    (inst684 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) h3.sp value2 112 rfl rfl slot3.1 slot3.1.2.1
  let u4 := storeStep l.actualEntry 684 u3 (a.physical (cell .linuxRV a.b 112)) 8
    ((BitVec.ofNat 64 (a.b.streamOffset job.source.slot) : Address).setWidth (8*8))
  change At (a := a) l u4 686 at p4
  have h4 : Active l a u4 686 q.wire.length := h3.storeNext p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 684,fetchWidth (address l.actualEntry 684) 684,
    [(.write,reg u3 .x2+112,8)]⟩] u3 u4 at r3
  rw [reg2 h3.sp] at r3
  have mem3 := slot_store (off := 684) (w := BitVec.ofNat 64 (a.b.streamOffset job.source.slot)) (s := u3) e slot3
  have b4 := bank.push (i := 112) g (by decide) (by decide)
    (by simp [dataSlots,saved]) mem3
  have tag4 : HasWord u4 22 next := tag3.storeKeep
  obtain ⟨r4,p5⟩ := one_sub e p4 (lhs := 9) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst686 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h4.connection h4.arena rfl
  rw [connDelta] at r4 p5
  let u5 := regStep l.actualEntry 686 u4 5 (BitVec.ofNat 64 a.b.connOffset)
  change At (a := a) l u5 690 at p5
  have h5 : Active l a u5 690 q.wire.length := h4.regNext p5 (by decide)
  have value4 : HasWord u5 5 (BitVec.ofNat 64 a.b.connOffset) := word_set (validReg _ (by decide)) _
  have tag5 : HasWord u5 22 next := tag4.regKeep (by decide)
  have slot5 := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨mv5,p6⟩ := one_store8 e p5 (base := 2) (src := 5) (by decide +kernel)
    (inst690 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 120) h5.sp value4 120 rfl rfl slot5.1 slot5.1.2.1
  let u6 := storeStep l.actualEntry 690 u5 (a.physical (cell .linuxRV a.b 120)) 8
    ((BitVec.ofNat 64 a.b.connOffset : Address).setWidth (8*8))
  change At (a := a) l u6 692 at p6
  have h6 : Active l a u6 692 q.wire.length := h5.storeNext p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 690,fetchWidth (address l.actualEntry 690) 690,
    [(.write,reg u5 .x2+120,8)]⟩] u5 u6 at r5
  rw [reg2 h5.sp] at r5
  have mem5 := slot_store (off := 690) (w := BitVec.ofNat 64 a.b.connOffset) (s := u5) e slot5
  have b5 := b4.push (i := 120) g (by decide) (by decide)
    (by simp [dataSlots,saved]) mem5
  have tag6 : HasWord u6 22 next := tag5.storeKeep
  refine ⟨u6,?_,h6,b5,tag6,?_⟩
  · rw [stageLog1,e.located.entry]
    exact r2.path.append (r3.append (r4.path.append (r5)))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 680) (by change 680 + _ ≤ 774;have := (fw 680).2;omega) (fw 680).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 684) (by change 684 + _ ≤ 774;have := (fw 684).2;omega) (fw 684).1 (singleAccess (x := (.write,cell .linuxRV a.b 112,8)) (g.cellWrite (i := 112) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 686) (by change 686 + _ ≤ 774;have := (fw 686).2;omega) (fw 686).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 690) (by change 690 + _ ≤ 774;have := (fw 690).2;omega) (fw 690).1 (singleAccess (x := (.write,cell .linuxRV a.b 120,8)) (g.cellWrite (i := 120) (by decide)))) ?_
  exact .empty

def stageLog2 (b : Buffers) : List Event :=
  [⟨address b.entry 692,fetchWidth (address b.entry 692) 692,[(.read,b.request+8,8)]⟩,
   ⟨address b.entry 696,fetchWidth (address b.entry 696) 696,[(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 698,fetchWidth (address b.entry 698) 698,[]⟩,
   ⟨address b.entry 702,fetchWidth (address b.entry 702) 702,[(.write,cell .linuxRV b 136,8)]⟩,
   ⟨address b.entry 704,fetchWidth (address b.entry 704) 704,[]⟩,
   ⟨address b.entry 708,fetchWidth (address b.entry 708) 708,[(.write,cell .linuxRV b 144,8)]⟩]

theorem stageWriter2 (e : Loaded l a) (h : Active l a s 692 q.wire.length)
    (bank : Installed .linuxRV a.b m (bytes a s) ((120,BitVec.ofNat 64 a.b.connOffset)::(112,BitVec.ofNat 64 (a.b.streamOffset job.source.slot))::dataSlots a))
    (link : HasWord s 22 (next))
    (data : DataView .linuxRV a.b (bytes a a.initial) m q xs) :
    ∃ t, Path engine .linuxRV a.b (stageLog2 a.b) s t ∧
      Active l a t 710 q.wire.length ∧
      Installed .linuxRV a.b m (bytes a t) ((144,BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8))::(136,BitVec.ofNat 64 (q.room a.b.q))::(128,a.b.gate.spaceFlags.toBitVec)::(120,BitVec.ofNat 64 a.b.connOffset)::(112,BitVec.ofNat 64 (a.b.streamOffset job.source.slot))::dataSlots a) ∧
      HasWord t 22 next ∧ Scoped .linuxRV a.b (stageLog2 a.b) := by
  have g := e.geometry
  have fit := data.room
  have h6 := h
  have p6 : At (a := a) l s 692 := h.atSite
  have rd : canRead a.b (a.b.request+8) 8 :=
    ⟨by decide,g.requestAligned (d := 8) (by decide) (by decide),
      .inr (.inl (g.requestRead (d := 8) (by decide)))⟩
  have load : mappedBytes (mapping a s) (a.b.request+8) 8 = a.b.gate.spaceFlags.toBitVec :=
    g.spaceValue (fun _ ok => mappedWord ok rfl) (current := fun v => mappedBytes (mapping a s) v 8)
      (fun _ ok => mappedWord ok rfl) e.fields data bank
  obtain ⟨mv6,p7⟩ := one_load8 e p6 (src := 24) (dst := 5) (by decide +kernel)
    (inst692 s (e.controls _ p6.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h6.space
    0 rfl (a.b.request+8) (by change a.b.request+8+0 = _;simp) rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [load] at mv6 p7
  have r6 := mv6.path
  let u7 := regStep l.actualEntry 692 s 5 (a.b.gate.spaceFlags.toBitVec)
  change At (a := a) l u7 696 at p7
  have h7 : Active l a u7 696 q.wire.length := h6.regNext p7 (by decide)
  have value6 : HasWord u7 5 (a.b.gate.spaceFlags.toBitVec) := word_set (validReg _ (by decide)) _
  change Path engine .linuxRV a.b [⟨address l.actualEntry 692,fetchWidth (address l.actualEntry 692) 692,
    [(.read,reg s .x24,8)]⟩] s u7 at r6
  have readAddr : reg s .x24 = a.b.request+8 := by
    have ptr : s.regs.get? .x24 = some (a.b.request+8) := h6.space
    simp [reg,ptr]
  rw [readAddr] at r6
  have tag7 : HasWord u7 22 next := link.regKeep (by decide)
  have slot7 := wordSlot g (d := 128) (by decide) (by decide)
  obtain ⟨mv7,p8⟩ := one_store8 e p7 (base := 2) (src := 5) (by decide +kernel)
    (inst696 u7 (e.controls _ p7.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 128) h7.sp value6 128 rfl rfl slot7.1 slot7.1.2.1
  let u8 := storeStep l.actualEntry 696 u7 (a.physical (cell .linuxRV a.b 128)) 8
    ((a.b.gate.spaceFlags.toBitVec : Address).setWidth (8*8))
  change At (a := a) l u8 698 at p8
  have h8 : Active l a u8 698 q.wire.length := h7.storeNext p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 696,fetchWidth (address l.actualEntry 696) 696,
    [(.write,reg u7 .x2+128,8)]⟩] u7 u8 at r7
  rw [reg2 h7.sp] at r7
  have mem7 := slot_store (off := 696) (w := a.b.gate.spaceFlags.toBitVec) (s := u7) e slot7
  have b6 := bank.push (i := 128) g (by decide) (by decide)
    (by simp [dataSlots,saved]) mem7
  have tag8 : HasWord u8 22 next := tag7.storeKeep
  obtain ⟨r8,p9⟩ := one_sub e p8 (lhs := 20) (rhs := 19) (dst := 5) (by decide +kernel)
    (inst698 u8 (e.controls _ p8.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h8.limit h8.cursor rfl
  rw [roomSub fit] at r8 p9
  let u9 := regStep l.actualEntry 698 u8 5 (BitVec.ofNat 64 (q.room a.b.q))
  change At (a := a) l u9 702 at p9
  have h9 : Active l a u9 702 q.wire.length := h8.regNext p9 (by decide)
  have value8 : HasWord u9 5 (BitVec.ofNat 64 (q.room a.b.q)) := word_set (validReg _ (by decide)) _
  have tag9 : HasWord u9 22 next := tag8.regKeep (by decide)
  have slot9 := wordSlot g (d := 136) (by decide) (by decide)
  obtain ⟨mv9,p10⟩ := one_store8 e p9 (base := 2) (src := 5) (by decide +kernel)
    (inst702 u9 (e.controls _ p9.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 136) h9.sp value8 136 rfl rfl slot9.1 slot9.1.2.1
  let u10 := storeStep l.actualEntry 702 u9 (a.physical (cell .linuxRV a.b 136)) 8
    ((BitVec.ofNat 64 (q.room a.b.q) : Address).setWidth (8*8))
  change At (a := a) l u10 704 at p10
  have h10 : Active l a u10 704 q.wire.length := h9.storeNext p10
  have r9 := mv9.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 702,fetchWidth (address l.actualEntry 702) 702,
    [(.write,reg u9 .x2+136,8)]⟩] u9 u10 at r9
  rw [reg2 h9.sp] at r9
  have mem9 := slot_store (off := 702) (w := BitVec.ofNat 64 (q.room a.b.q)) (s := u9) e slot9
  have b7 := b6.push (i := 136) g (by decide) (by decide)
    (by simp [dataSlots,saved]) mem9
  have tag10 : HasWord u10 22 next := tag9.storeKeep
  obtain ⟨r10,p11⟩ := one_andi e p10 (src := 19) (dst := 5) (by decide +kernel)
    (inst704 u10 (e.controls _ p10.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h10.cursor 7 rfl
  rw [show sign_extend (m := 64) (7 : BitVec 12) = (7 : Address) from rfl,
    g.cursorLow] at r10 p11
  let u11 := regStep l.actualEntry 704 u10 5 (BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8))
  change At (a := a) l u11 708 at p11
  have h11 : Active l a u11 708 q.wire.length := h10.regNext p11 (by decide)
  have value10 : HasWord u11 5 (BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) := word_set (validReg _ (by decide)) _
  have tag11 : HasWord u11 22 next := tag10.regKeep (by decide)
  have slot11 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv11,p12⟩ := one_store8 e p11 (base := 2) (src := 5) (by decide +kernel)
    (inst708 u11 (e.controls _ p11.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h11.sp value10 144 rfl rfl slot11.1 slot11.1.2.1
  let u12 := storeStep l.actualEntry 708 u11 (a.physical (cell .linuxRV a.b 144)) 8
    ((BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8) : Address).setWidth (8*8))
  change At (a := a) l u12 710 at p12
  have h12 : Active l a u12 710 q.wire.length := h11.storeNext p12
  have r11 := mv11.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 708,fetchWidth (address l.actualEntry 708) 708,
    [(.write,reg u11 .x2+144,8)]⟩] u11 u12 at r11
  rw [reg2 h11.sp] at r11
  have mem11 := slot_store (off := 708) (w := BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) (s := u11) e slot11
  have b8 := b7.push (i := 144) g (by decide) (by decide)
    (by simp [dataSlots,saved]) mem11
  have tag12 : HasWord u12 22 next := tag11.storeKeep
  refine ⟨u12,?_,h12,b8,tag12,?_⟩
  · rw [stageLog2,e.located.entry]
    exact r6.append (r7.append (r8.path.append (r9.append (r10.path.append (r11)))))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 692) (by change 692 + _ ≤ 774;have := (fw 692).2;omega) (fw 692).1 (singleAccess (x := (.read,a.b.request+8,8)) rd.2.2)) ?_
  refine Scoped.cons (g.observed (d := 696) (by change 696 + _ ≤ 774;have := (fw 696).2;omega) (fw 696).1 (singleAccess (x := (.write,cell .linuxRV a.b 128,8)) (g.cellWrite (i := 128) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 698) (by change 698 + _ ≤ 774;have := (fw 698).2;omega) (fw 698).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 702) (by change 702 + _ ≤ 774;have := (fw 702).2;omega) (fw 702).1 (singleAccess (x := (.write,cell .linuxRV a.b 136,8)) (g.cellWrite (i := 136) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 704) (by change 704 + _ ≤ 774;have := (fw 704).2;omega) (fw 704).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 708) (by change 708 + _ ≤ 774;have := (fw 708).2;omega) (fw 708).1 (singleAccess (x := (.write,cell .linuxRV a.b 144,8)) (g.cellWrite (i := 144) (by decide)))) ?_
  exact .empty

def stageLog3 (b : Buffers) : List Event :=
  [⟨address b.entry 710,fetchWidth (address b.entry 710) 710,[]⟩,
   ⟨address b.entry 712,fetchWidth (address b.entry 712) 712,[]⟩,
   ⟨address b.entry 714,fetchWidth (address b.entry 714) 714,[]⟩,
   ⟨address b.entry 716,fetchWidth (address b.entry 716) 716,[]⟩,
   ⟨address b.entry 720,fetchWidth (address b.entry 720) 720,[]⟩]

theorem stageWriter3 (e : Loaded l a) (h : Active l a s 710 q.wire.length)
    (bank : Installed .linuxRV a.b m (bytes a s) ((144,BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8))::(136,BitVec.ofNat 64 (q.room a.b.q))::(128,a.b.gate.spaceFlags.toBitVec)::(120,BitVec.ofNat 64 a.b.connOffset)::(112,BitVec.ofNat 64 (a.b.streamOffset job.source.slot))::dataSlots a))
    (link : HasWord s 22 (next))
    :
    ∃ t, Path engine .linuxRV a.b (stageLog3 a.b) s t ∧
      BeforeWriter l a m q job next t ∧ Scoped .linuxRV a.b (stageLog3 a.b) := by
  have g := e.geometry
  have h12 := h
  have p12 : At (a := a) l s 710 := h.atSite
  obtain ⟨r12,p13⟩ := one_add e p12 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst710 s (e.controls _ p12.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h12.arena rfl
  rw [show (0 : Address) + a.b.arena = a.b.arena by simp] at p13 r12
  let u13 := regStep l.actualEntry 710 s 10 (a.b.arena)
  change At (a := a) l u13 712 at p13
  have h13 : Active l a u13 712 q.wire.length := h12.regNext p13 (by decide)
  have value12 : HasWord u13 10 (a.b.arena) := word_set (validReg _ (by decide)) _
  have tag13 : HasWord u13 22 next := link.regKeep (by decide)
  obtain ⟨r13,p14⟩ := one_addi e p13 (src := 2) (dst := 11) (by decide +kernel)
    (inst712 u13 (e.controls _ p13.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h13.sp 112 rfl
  let u14 := regStep l.actualEntry 712 u13 11 (localPtr .linuxRV a.b 0)
  change At (a := a) l u14 714 at p14
  have h14 : Active l a u14 714 q.wire.length := h13.regNext p14 (by decide)
  have value13 : HasWord u14 11 (localPtr .linuxRV a.b 0) := word_set (validReg _ (by decide)) _
  have tag14 : HasWord u14 22 next := tag13.regKeep (by decide)
  obtain ⟨r14,p15⟩ := one_add e p14 (lhs := 0) (rhs := 21) (dst := 12) (by decide +kernel)
    (inst714 u14 (e.controls _ p14.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h14.packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at p15 r14
  let u15 := regStep l.actualEntry 714 u14 12 (a.b.packet)
  change At (a := a) l u15 716 at p15
  have h15 : Active l a u15 716 q.wire.length := h14.regNext p15 (by decide)
  have value14 : HasWord u15 12 (a.b.packet) := word_set (validReg _ (by decide)) _
  have tag15 : HasWord u15 22 next := tag14.regKeep (by decide)
  obtain ⟨r15,p16⟩ := one_andi e p15 (src := 19) (dst := 13) (by decide +kernel)
    (inst716 u15 (e.controls _ p15.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h15.cursor 4088 rfl
  rw [show sign_extend (m := 64) (4088 : BitVec 12) = (-8 : Address) from rfl,
    g.cursorHigh] at r15 p16
  let u16 := regStep l.actualEntry 716 u15 13 (alignedOutput a.b q.wire.length)
  change At (a := a) l u16 720 at p16
  have h16 : Active l a u16 720 q.wire.length := h15.regNext p16 (by decide)
  have value15 : HasWord u16 13 (alignedOutput a.b q.wire.length) := word_set (validReg _ (by decide)) _
  have tag16 : HasWord u16 22 next := tag15.regKeep (by decide)
  obtain ⟨r16,p17⟩ := one_addi e p16 (src := 2) (dst := 14) (by decide +kernel)
    (inst720 u16 (e.controls _ p16.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h16.sp 152 rfl
  let u17 := regStep l.actualEntry 720 u16 14 (localPtr .linuxRV a.b 40)
  change At (a := a) l u17 722 at p17
  have h17 : Active l a u17 722 q.wire.length := h16.regNext p17 (by decide)
  have value16 : HasWord u17 14 (localPtr .linuxRV a.b 40) := word_set (validReg _ (by decide)) _
  have tag17 : HasWord u17 22 next := tag16.regKeep (by decide)
  refine ⟨u17,?_,⟨h17,bank,?_,?_,?_,?_,value16,tag17⟩,?_⟩
  · rw [stageLog3,e.located.entry]
    exact r12.path.append (r13.path.append (r14.path.append (r15.path.append (r16.path))))
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact value12
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    exact value13
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact value14
  · iterate 1 (apply HasWord.regKeep _ (by decide))
    exact value15
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 710) (by change 710 + _ ≤ 774;have := (fw 710).2;omega) (fw 710).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 712) (by change 712 + _ ≤ 774;have := (fw 712).2;omega) (fw 712).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 714) (by change 714 + _ ≤ 774;have := (fw 714).2;omega) (fw 714).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 716) (by change 716 + _ ≤ 774;have := (fw 716).2;omega) (fw 716).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 720) (by change 720 + _ ≤ 774;have := (fw 720).2;omega) (fw 720).1 noAccess) ?_
  exact .empty

def stageLog (b : Buffers) := stageLog1 b ++ stageLog2 b ++ stageLog3 b

theorem stageWriter (e : Loaded l a) (h : Active l a s 680 q.wire.length)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (link : HasWord s 22 (next))
    (ptr : HasWord s 10 (a.b.stream job.source.slot))
    (data : DataView .linuxRV a.b (bytes a a.initial) m q xs) :
    ∃ t, Path engine .linuxRV a.b (stageLog a.b) s t ∧
      BeforeWriter l a m q job next t ∧ Scoped .linuxRV a.b (stageLog a.b) := by
  obtain ⟨t,r1,h1,b1,l1,c1⟩ := stageWriter1 (q := q) (job := job) e h bank link ptr
  obtain ⟨u,r2,h2,b2,l2,c2⟩ := stageWriter2 (job := job) e h1 b1 l1 data
  obtain ⟨v,r3,ok,c3⟩ := stageWriter3 (job := job) (q := q) e h2 b2 l2
  exact ⟨v,(r1.append r2).append r3,ok,(c1.append c2).append c3⟩

end Quic.AppFrames.RISCV64
