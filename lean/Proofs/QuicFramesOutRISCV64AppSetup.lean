import Proofs.QuicFramesOutRISCV64AppSites
import Proofs.QuicFramesOutRISCV64CloseEnd
import Proofs.QuicFramesOutRISCV64Invoke

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

variable {q : Quic.FramesOut.State}

def appSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 810,fetchWidth (address b.entry 810) 810,[]⟩,
   ⟨address b.entry 814,fetchWidth (address b.entry 814) 814,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 816,fetchWidth (address b.entry 816) 816,[(.read,b.sprec,8)]⟩,
   ⟨address b.entry 820,fetchWidth (address b.entry 820) 820,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 822,fetchWidth (address b.entry 822) 822,[]⟩,
   ⟨address b.entry 826,fetchWidth (address b.entry 826) 826,[(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 828,fetchWidth (address b.entry 828) 828,[]⟩,
   ⟨address b.entry 832,fetchWidth (address b.entry 832) 832,[(.write,cell .linuxRV b 136,8)]⟩,
   ⟨address b.entry 834,fetchWidth (address b.entry 834) 834,[]⟩,
   ⟨address b.entry 836,fetchWidth (address b.entry 836) 836,[]⟩,
   ⟨address b.entry 838,fetchWidth (address b.entry 838) 838,[]⟩,
   ⟨address b.entry 840,fetchWidth (address b.entry 840) 840,[]⟩,
   ⟨address b.entry 844,fetchWidth (address b.entry 844) 844,[]⟩]

theorem appSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (appSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 810)
    (by change 810 + _ ≤ 1012;have := (fw 810).2;omega) (fw 810).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 814)
    (by change 814 + _ ≤ 1012;have := (fw 814).2;omega) (fw 814).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (g.cellWrite (i := 112) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 816)
    (by change 816 + _ ≤ 1012;have := (fw 816).2;omega) (fw 816).1 (singleAccess
      (x := (.read,a.b.sprec,8)) (show reads .linuxRV a.b a.b.sprec 8 from .inl (by simpa using g.spaceRead (i := 0) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 820)
    (by change 820 + _ ≤ 1012;have := (fw 820).2;omega) (fw 820).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 120,8)) (g.cellWrite (i := 120) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 822)
    (by change 822 + _ ≤ 1012;have := (fw 822).2;omega) (fw 822).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 826)
    (by change 826 + _ ≤ 1012;have := (fw 826).2;omega) (fw 826).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 128,8)) (g.cellWrite (i := 128) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 828)
    (by change 828 + _ ≤ 1012;have := (fw 828).2;omega) (fw 828).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 832)
    (by change 832 + _ ≤ 1012;have := (fw 832).2;omega) (fw 832).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 136,8)) (g.cellWrite (i := 136) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 834)
    (by change 834 + _ ≤ 1012;have := (fw 834).2;omega) (fw 834).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 836)
    (by change 836 + _ ≤ 1012;have := (fw 836).2;omega) (fw 836).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 838)
    (by change 838 + _ ≤ 1012;have := (fw 838).2;omega) (fw 838).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 840)
    (by change 840 + _ ≤ 1012;have := (fw 840).2;omega) (fw 840).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 844)
    (by change 844 + _ ≤ 1012;have := (fw 844).2;omega) (fw 844).1 noAccess) ?_
  exact .empty

theorem appSetup (e : Loaded l a) (h : Active l a s 810 q.app.wire.length)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (dv : DataView .linuxRV a.b (bytes a a.initial) m q) :
    ∃ t, Path engine .linuxRV a.b (appSetupLog a.b) s t ∧
      Active l a t 846 q.app.wire.length ∧
      Installed .linuxRV a.b m (bytes a t) (appSlots .linuxRV a.b q (dataSlots a)) ∧
      HasWord t 10 (a.b.arena) ∧
      HasWord t 11 (scratchAt .linuxRV a.b 0) ∧
      HasWord t 12 (a.b.packet) ∧
      HasWord t 13 (appOutput a.b q.app.wire.length) ∧
      HasWord t 14 (scratchAt .linuxRV a.b 32) := by
  have g := e.geometry
  have delta : a.b.connection - a.b.arena = BitVec.ofNat 64 a.b.connOffset := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  have hit : inside a.b.state a.b.sprec 8 := by simpa using g.spaceRead (i := 0) (by decide)
  have p0 := h.atSite
  have h0 := h
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 9) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst810 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.connection h.arena rfl
  rw [delta] at mv0 p1
  let u1 := regStep l.actualEntry 810 s 5 (BitVec.ofNat 64 a.b.connOffset)
  have val0 : HasWord u1 5 (BitVec.ofNat 64 a.b.connOffset) := word_set (validReg _ (by decide)) _
  change At (a := a) l u1 814 at p1
  have h1 : Active l a u1 814 q.app.wire.length := h0.regNext p1 (by decide)
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 810,fetchWidth (address l.actualEntry 810) 810,
    []⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have slot1 := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst814 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 a.b.connOffset) (cell .linuxRV a.b 112) h1.sp val0 112 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 814 u1 (a.physical (cell .linuxRV a.b 112)) 8
    ((BitVec.ofNat 64 a.b.connOffset : Address).setWidth (8*8))
  have mem1 := slot_store (off := 814) (w := BitVec.ofNat 64 a.b.connOffset) (s := u1) e slot1
  have bank1 := bank.push (i := 112) (w := BitVec.ofNat 64 a.b.connOffset) g
    (by decide) (by decide) (by simp [dataSlots,saved]) mem1
  change At (a := a) l u2 816 at p2
  have h2 : Active l a u2 816 q.app.wire.length := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 814,fetchWidth (address l.actualEntry 814) 814,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 h1.sp] at r1
  have can : canRead a.b a.b.sprec 8 :=
    ⟨by decide,by simpa using g.spaceAligned (i := 0) (by decide) (by decide),.inl hit⟩
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 24) (dst := 5) (by decide +kernel)
    (inst816 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h2.sprec 0 rfl a.b.sprec (by change a.b.sprec + 0 = _;simp) can (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have keys : mappedBytes (mapping a u2) a.b.sprec 8 = q.app.gate.spaceFlags.toBitVec :=
    (mappedWord (subvalid g.state hit) rfl).trans ((bank1.arenaWord g hit).trans dv.spaceFlags)
  rw [keys] at mv2 p3
  have ptr : reg u2 .x24 = a.b.sprec := by
    have eq : u2.regs.get? .x24 = some a.b.sprec := h2.sprec
    simp [reg,eq]
  let u3 := regStep l.actualEntry 816 u2 5 (q.app.gate.spaceFlags.toBitVec)
  have val2 : HasWord u3 5 (q.app.gate.spaceFlags.toBitVec) := word_set (validReg _ (by decide)) _
  change At (a := a) l u3 820 at p3
  have h3 : Active l a u3 820 q.app.wire.length := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 816,fetchWidth (address l.actualEntry 816) 816,
    [(.read,reg u2 .x24,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,ptr] at r2
  have slot3 := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 5) (by decide +kernel)
    (inst820 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (q.app.gate.spaceFlags.toBitVec) (cell .linuxRV a.b 120) h3.sp val2 120 rfl rfl slot3.1 slot3.1.2.1
  let u4 := storeStep l.actualEntry 820 u3 (a.physical (cell .linuxRV a.b 120)) 8
    ((q.app.gate.spaceFlags.toBitVec : Address).setWidth (8*8))
  have mem3 := slot_store (off := 820) (w := q.app.gate.spaceFlags.toBitVec) (s := u3) e slot3
  have bank3 := bank1.push (i := 120) (w := q.app.gate.spaceFlags.toBitVec) g
    (by decide) (by decide) (by simp [dataSlots,saved]) mem3
  change At (a := a) l u4 822 at p4
  have h4 : Active l a u4 822 q.app.wire.length := h3.storeNext p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 820,fetchWidth (address l.actualEntry 820) 820,
    [(.write,reg u3 .x2+120,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 h3.sp] at r3
  obtain ⟨mv4,p5⟩ := one_sub e p4 (lhs := 20) (rhs := 19) (dst := 5) (by decide +kernel)
    (inst822 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h4.limit h4.cursor rfl
  rw [g.appRoomWord dv.room] at mv4 p5
  let u5 := regStep l.actualEntry 822 u4 5 (BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length)))
  have val4 : HasWord u5 5 (BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length))) := word_set (validReg _ (by decide)) _
  change At (a := a) l u5 826 at p5
  have h5 : Active l a u5 826 q.app.wire.length := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 822,fetchWidth (address l.actualEntry 822) 822,
    []⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have slot5 := wordSlot g (d := 128) (by decide) (by decide)
  obtain ⟨mv5,p6⟩ := one_store8 e p5 (base := 2) (src := 5) (by decide +kernel)
    (inst826 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length))) (cell .linuxRV a.b 128) h5.sp val4 128 rfl rfl slot5.1 slot5.1.2.1
  let u6 := storeStep l.actualEntry 826 u5 (a.physical (cell .linuxRV a.b 128)) 8
    ((BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length)) : Address).setWidth (8*8))
  have mem5 := slot_store (off := 826) (w := BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length))) (s := u5) e slot5
  have bank5 := bank3.push (i := 128) (w := BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length))) g
    (by decide) (by decide) (by simp [dataSlots,saved]) mem5
  change At (a := a) l u6 828 at p6
  have h6 : Active l a u6 828 q.app.wire.length := h5.storeNext p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 826,fetchWidth (address l.actualEntry 826) 826,
    [(.write,reg u5 .x2+128,8)]⟩] u5 u6 at r5
  rw [← e.located.entry,reg2 h5.sp] at r5
  obtain ⟨mv6,p7⟩ := one_andi e p6 (src := 19) (dst := 5) (by decide +kernel)
    (inst828 u6 (e.controls _ p6.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.cursor 7 rfl
  rw [show a.b.atByte q.app.wire.length &&& sign_extend (m := 64) (7 : BitVec 12) = BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8) from g.appLow _] at mv6 p7
  let u7 := regStep l.actualEntry 828 u6 5 (BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8))
  have val6 : HasWord u7 5 (BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8)) := word_set (validReg _ (by decide)) _
  change At (a := a) l u7 832 at p7
  have h7 : Active l a u7 832 q.app.wire.length := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 828,fetchWidth (address l.actualEntry 828) 828,
    []⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have slot7 := wordSlot g (d := 136) (by decide) (by decide)
  obtain ⟨mv7,p8⟩ := one_store8 e p7 (base := 2) (src := 5) (by decide +kernel)
    (inst832 u7 (e.controls _ p7.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8)) (cell .linuxRV a.b 136) h7.sp val6 136 rfl rfl slot7.1 slot7.1.2.1
  let u8 := storeStep l.actualEntry 832 u7 (a.physical (cell .linuxRV a.b 136)) 8
    ((BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8) : Address).setWidth (8*8))
  have mem7 := slot_store (off := 832) (w := BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8)) (s := u7) e slot7
  have bank7 := bank5.push (i := 136) (w := BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8)) g
    (by decide) (by decide) (by simp [dataSlots,saved]) mem7
  change At (a := a) l u8 834 at p8
  have h8 : Active l a u8 834 q.app.wire.length := h7.storeNext p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 832,fetchWidth (address l.actualEntry 832) 832,
    [(.write,reg u7 .x2+136,8)]⟩] u7 u8 at r7
  rw [← e.located.entry,reg2 h7.sp] at r7
  obtain ⟨mv8,p9⟩ := one_add e p8 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst834 u8 (e.controls _ p8.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h8.arena rfl
  rw [show (0 : Address) + a.b.arena = a.b.arena by simp] at mv8 p9
  let u9 := regStep l.actualEntry 834 u8 10 (a.b.arena)
  have val8 : HasWord u9 10 (a.b.arena) := word_set (validReg _ (by decide)) _
  change At (a := a) l u9 836 at p9
  have h9 : Active l a u9 836 q.app.wire.length := h8.regNext p9 (by decide)
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 834,fetchWidth (address l.actualEntry 834) 834,
    []⟩] u8 u9 at r8
  rw [← e.located.entry] at r8
  obtain ⟨mv9,p10⟩ := one_addi e p9 (src := 2) (dst := 11) (by decide +kernel)
    (inst836 u9 (e.controls _ p9.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h9.sp 112 rfl
  let u10 := regStep l.actualEntry 836 u9 11 (cell .linuxRV a.b 112)
  have val9 : HasWord u10 11 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  change At (a := a) l u10 838 at p10
  have h10 : Active l a u10 838 q.app.wire.length := h9.regNext p10 (by decide)
  have r9 := mv9.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 836,fetchWidth (address l.actualEntry 836) 836,
    []⟩] u9 u10 at r9
  rw [← e.located.entry] at r9
  obtain ⟨mv10,p11⟩ := one_add e p10 (lhs := 0) (rhs := 21) (dst := 12) (by decide +kernel)
    (inst838 u10 (e.controls _ p10.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h10.packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at mv10 p11
  let u11 := regStep l.actualEntry 838 u10 12 (a.b.packet)
  have val10 : HasWord u11 12 (a.b.packet) := word_set (validReg _ (by decide)) _
  change At (a := a) l u11 840 at p11
  have h11 : Active l a u11 840 q.app.wire.length := h10.regNext p11 (by decide)
  have r10 := mv10.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 838,fetchWidth (address l.actualEntry 838) 838,
    []⟩] u10 u11 at r10
  rw [← e.located.entry] at r10
  obtain ⟨mv11,p12⟩ := one_andi e p11 (src := 19) (dst := 13) (by decide +kernel)
    (inst840 u11 (e.controls _ p11.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h11.cursor 4088 rfl
  rw [show a.b.atByte q.app.wire.length &&& sign_extend (m := 64) (4088 : BitVec 12) = appOutput a.b q.app.wire.length from g.appHigh _] at mv11 p12
  let u12 := regStep l.actualEntry 840 u11 13 (appOutput a.b q.app.wire.length)
  have val11 : HasWord u12 13 (appOutput a.b q.app.wire.length) := word_set (validReg _ (by decide)) _
  change At (a := a) l u12 844 at p12
  have h12 : Active l a u12 844 q.app.wire.length := h11.regNext p12 (by decide)
  have r11 := mv11.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 840,fetchWidth (address l.actualEntry 840) 840,
    []⟩] u11 u12 at r11
  rw [← e.located.entry] at r11
  obtain ⟨mv12,p13⟩ := one_addi e p12 (src := 2) (dst := 14) (by decide +kernel)
    (inst844 u12 (e.controls _ p12.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h12.sp 144 rfl
  let u13 := regStep l.actualEntry 844 u12 14 (cell .linuxRV a.b 144)
  have val12 : HasWord u13 14 (cell .linuxRV a.b 144) := word_set (validReg _ (by decide)) _
  change At (a := a) l u13 846 at p13
  have h13 : Active l a u13 846 q.app.wire.length := h12.regNext p13 (by decide)
  have r12 := mv12.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 844,fetchWidth (address l.actualEntry 844) 844,
    []⟩] u12 u13 at r12
  rw [← e.located.entry] at r12
  refine ⟨u13,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12)))))))))))),
    h13,bank7,?_,?_,?_,?_,val12⟩
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact val8
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    exact val9
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact val10
  · iterate 1 (apply HasWord.regKeep _ (by decide))
    exact val11

end Quic.FramesOut.RISCV64
