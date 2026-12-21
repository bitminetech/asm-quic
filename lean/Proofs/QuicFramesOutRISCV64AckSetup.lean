import Proofs.QuicFramesOutRISCV64AckCallSites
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

def ackSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 142,fetchWidth (address b.entry 142) 142,[]⟩,
   ⟨address b.entry 146,fetchWidth (address b.entry 146) 146,[]⟩,
   ⟨address b.entry 150,fetchWidth (address b.entry 150) 150,[(.read,b.arena+208,8)]⟩,
   ⟨address b.entry 154,fetchWidth (address b.entry 154) 154,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 156,fetchWidth (address b.entry 156) 156,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 158,fetchWidth (address b.entry 158) 158,[(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 160,fetchWidth (address b.entry 160) 160,[]⟩,
   ⟨address b.entry 162,fetchWidth (address b.entry 162) 162,[]⟩,
   ⟨address b.entry 164,fetchWidth (address b.entry 164) 164,[]⟩]

theorem ackSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (ackSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 142)
    (by change 142 + _ ≤ 1012;have := (fw 142).2;omega) (fw 142).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 146)
    (by change 146 + _ ≤ 1012;have := (fw 146).2;omega) (fw 146).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 150)
    (by change 150 + _ ≤ 1012;have := (fw 150).2;omega) (fw 150).1 (singleAccess
      (x := (.read,a.b.arena+208,8)) (show reads .linuxRV a.b (a.b.arena+208) 8 from .inl g.clockRead))) ?_
  refine Scoped.cons (g.observed (d := 154)
    (by change 154 + _ ≤ 1012;have := (fw 154).2;omega) (fw 154).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (g.cellWrite (i := 112) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by change 156 + _ ≤ 1012;have := (fw 156).2;omega) (fw 156).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 120,8)) (g.cellWrite (i := 120) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 158)
    (by change 158 + _ ≤ 1012;have := (fw 158).2;omega) (fw 158).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 128,8)) (g.cellWrite (i := 128) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by change 160 + _ ≤ 1012;have := (fw 160).2;omega) (fw 160).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 162)
    (by change 162 + _ ≤ 1012;have := (fw 162).2;omega) (fw 162).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 164)
    (by change 164 + _ ≤ 1012;have := (fw 164).2;omega) (fw 164).1 noAccess) ?_
  exact .empty

theorem ackSetup (e : Loaded l a) (start : Opened l a s 142) :
    ∃ t, Path engine .linuxRV a.b (ackSetupLog a.b) s t ∧
      Active l a t 166 0 ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (ackSlots .linuxRV a.b (dataSlots a)) ∧
      HasWord t 10 a.b.sprec ∧
      HasWord t 11 (scratchAt .linuxRV a.b 0) ∧
      HasWord t 12 a.b.output ∧
      HasWord t 13 (scratchAt .linuxRV a.b 24) := by
  have g := e.geometry
  have h := start.1
  have bank := start.2
  have p0 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 20) (dst := 12) (by decide +kernel)
    (inst142 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.limit 2912 rfl
  rw [show a.b.limit + sign_extend (m := 64) (2912 : BitVec 12) = a.b.output by
    rw [← ackOutput a.b,BitVec.sub_eq_add_neg];rfl] at mv0 p1
  let u1 := regStep l.actualEntry 142 s 12 (a.b.output)
  have val0 : HasWord u1 12 (a.b.output) := word_set (validReg _ (by decide)) _
  change At (a := a) l u1 146 at p1
  have h1 : Active l a u1 146 0 := h.regNext p1 (by decide)
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 142,fetchWidth (address l.actualEntry 142) 142,
    []⟩] s u1 at r0
  rw [← e.located.entry] at r0
  obtain ⟨mv1,p2⟩ := one_sub e p1 (lhs := 19) (rhs := 12) (dst := 5) (by decide +kernel)
    (inst146 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1.cursor val0 rfl
  rw [ackStart] at mv1 p2
  let u2 := regStep l.actualEntry 146 u1 5 (BitVec.ofNat 64 a.b.start)
  have val1 : HasWord u2 5 (BitVec.ofNat 64 a.b.start) := word_set (validReg _ (by decide)) _
  change At (a := a) l u2 150 at p2
  have h2 : Active l a u2 150 0 := h1.regNext p2 (by decide)
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 146,fetchWidth (address l.actualEntry 146) 146,
    []⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have can : canRead a.b (a.b.arena+208) 8 := ⟨by decide,g.clockAligned,.inl g.clockRead⟩
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 25) (dst := 6) (by decide +kernel)
    (inst150 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h2.arena 208 rfl (a.b.arena+208) rfl can (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have now : mappedBytes (mapping a u2) (a.b.arena+208) 8 = BitVec.ofNat 64 a.b.now := (start.ackData e).now
  rw [now] at mv2 p3
  let u3 := regStep l.actualEntry 150 u2 6 (BitVec.ofNat 64 a.b.now)
  have val2 : HasWord u3 6 (BitVec.ofNat 64 a.b.now) := word_set (validReg _ (by decide)) _
  have arena : reg u2 .x25 = a.b.arena := by
    have eq : u2.regs.get? .x25 = some a.b.arena := h2.arena
    simp [reg,eq]
  change At (a := a) l u3 154 at p3
  have h3 : Active l a u3 154 0 := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 150,fetchWidth (address l.actualEntry 150) 150,
    [(.read,reg u2 .x25+208,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,arena] at r2
  have slot3 := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 5) (by decide +kernel)
    (inst154 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 a.b.start) (cell .linuxRV a.b 112) h3.sp (val1.regKeep (by decide)) 112 rfl rfl slot3.1 slot3.1.2.1
  let u4 := storeStep l.actualEntry 154 u3 (a.physical (cell .linuxRV a.b 112)) 8
    ((BitVec.ofNat 64 a.b.start : Address).setWidth (8*8))
  have mem3 := slot_store (off := 154) (w := BitVec.ofNat 64 a.b.start) (s := u3) e slot3
  have bank3 := bank.push (i := 112) (w := BitVec.ofNat 64 a.b.start) g
    (by decide) (by decide) (by simp [dataSlots,saved]) mem3
  change At (a := a) l u4 156 at p4
  have h4 : Active l a u4 156 0 := h3.storeNext p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 154,fetchWidth (address l.actualEntry 154) 154,
    [(.write,reg u3 .x2+112,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 h3.sp] at r3
  have slot4 := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨mv4,p5⟩ := one_store8 e p4 (base := 2) (src := 6) (by decide +kernel)
    (inst156 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 a.b.now) (cell .linuxRV a.b 120) h4.sp val2.storeKeep 120 rfl rfl slot4.1 slot4.1.2.1
  let u5 := storeStep l.actualEntry 156 u4 (a.physical (cell .linuxRV a.b 120)) 8
    ((BitVec.ofNat 64 a.b.now : Address).setWidth (8*8))
  have mem4 := slot_store (off := 156) (w := BitVec.ofNat 64 a.b.now) (s := u4) e slot4
  have bank4 := bank3.push (i := 120) (w := BitVec.ofNat 64 a.b.now) g
    (by decide) (by decide) (by simp [dataSlots,saved]) mem4
  change At (a := a) l u5 158 at p5
  have h5 : Active l a u5 158 0 := h4.storeNext p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 156,fetchWidth (address l.actualEntry 156) 156,
    [(.write,reg u4 .x2+120,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,reg2 h4.sp] at r4
  have slot5 := wordSlot g (d := 128) (by decide) (by decide)
  obtain ⟨mv5,p6⟩ := one_store8 e p5 (base := 2) (src := 18) (by decide +kernel)
    (inst158 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 a.b.space) (cell .linuxRV a.b 128) h5.sp h5.space 128 rfl rfl slot5.1 slot5.1.2.1
  let u6 := storeStep l.actualEntry 158 u5 (a.physical (cell .linuxRV a.b 128)) 8
    ((BitVec.ofNat 64 a.b.space : Address).setWidth (8*8))
  have mem5 := slot_store (off := 158) (w := BitVec.ofNat 64 a.b.space) (s := u5) e slot5
  have bank5 := bank4.push (i := 128) (w := BitVec.ofNat 64 a.b.space) g
    (by decide) (by decide) (by simp [dataSlots,saved]) mem5
  change At (a := a) l u6 160 at p6
  have h6 : Active l a u6 160 0 := h5.storeNext p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 158,fetchWidth (address l.actualEntry 158) 158,
    [(.write,reg u5 .x2+128,8)]⟩] u5 u6 at r5
  rw [← e.located.entry,reg2 h5.sp] at r5
  obtain ⟨mv6,p7⟩ := one_add e p6 (lhs := 0) (rhs := 24) (dst := 10) (by decide +kernel)
    (inst160 u6 (e.controls _ p6.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h6.sprec rfl
  rw [show (0 : Address) + a.b.sprec = a.b.sprec by simp] at mv6 p7
  let u7 := regStep l.actualEntry 160 u6 10 (a.b.sprec)
  have val6 : HasWord u7 10 (a.b.sprec) := word_set (validReg _ (by decide)) _
  change At (a := a) l u7 162 at p7
  have h7 : Active l a u7 162 0 := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 160,fetchWidth (address l.actualEntry 160) 160,
    []⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  obtain ⟨mv7,p8⟩ := one_addi e p7 (src := 2) (dst := 11) (by decide +kernel)
    (inst162 u7 (e.controls _ p7.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h7.sp 112 rfl
  let u8 := regStep l.actualEntry 162 u7 11 (cell .linuxRV a.b 112)
  have val7 : HasWord u8 11 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  change At (a := a) l u8 164 at p8
  have h8 : Active l a u8 164 0 := h7.regNext p8 (by decide)
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 162,fetchWidth (address l.actualEntry 162) 162,
    []⟩] u7 u8 at r7
  rw [← e.located.entry] at r7
  obtain ⟨mv8,p9⟩ := one_addi e p8 (src := 2) (dst := 13) (by decide +kernel)
    (inst164 u8 (e.controls _ p8.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h8.sp 136 rfl
  let u9 := regStep l.actualEntry 164 u8 13 (cell .linuxRV a.b 136)
  have val8 : HasWord u9 13 (cell .linuxRV a.b 136) := word_set (validReg _ (by decide)) _
  change At (a := a) l u9 166 at p9
  have h9 : Active l a u9 166 0 := h8.regNext p9 (by decide)
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 164,fetchWidth (address l.actualEntry 164) 164,
    []⟩] u8 u9 at r8
  rw [← e.located.entry] at r8
  have mid : HasWord u3 12 a.b.output := (val0.regKeep (by decide)).regKeep (by decide)
  have kept : HasWord u6 12 a.b.output := mid.storeKeep.storeKeep.storeKeep
  exact ⟨u9,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8)))))))),h9,bank5,
    (val6.regKeep (by decide)).regKeep (by decide),val7.regKeep (by decide),
    ((kept.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),val8⟩

end Quic.FramesOut.RISCV64
