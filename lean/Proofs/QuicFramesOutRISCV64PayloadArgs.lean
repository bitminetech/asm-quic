import Proofs.QuicFramesOutRISCV64PayloadSites
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


structure PayloadArgs (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (q : Quic.FramesOut.State) : Prop where
  active : Active l a s 680 (sizeCursor a.b q)
  dst : HasWord s 10 (a.b.atByte (payloadStart a.b q))
  src : HasWord s 11 (sourceAt a.b q)
  count : HasWord s 12 (sendWord a.b q)
  state : ∃ m, Installed .linuxRV a.b m (bytes a s) (cryptoSlots a q) ∧
    DataView .linuxRV a.b (bytes a a.initial) m (headerState a.b q)

def payloadArgsLog (b : Buffers) : List Event :=
  [⟨address b.entry 666,fetchWidth (address b.entry 666) 666,[(.read,b.sprec+368,8)]⟩,
   ⟨address b.entry 670,fetchWidth (address b.entry 670) 670,[]⟩,
   ⟨address b.entry 672,fetchWidth (address b.entry 672) 672,[(.read,cell .linuxRV b 192,8)]⟩,
   ⟨address b.entry 674,fetchWidth (address b.entry 674) 674,[(.read,cell .linuxRV b 200,8)]⟩,
   ⟨address b.entry 676,fetchWidth (address b.entry 676) 676,[]⟩,
   ⟨address b.entry 678,fetchWidth (address b.entry 678) 678,[]⟩]

theorem payloadArgsScope (e : Loaded l a) : Scoped .linuxRV a.b (payloadArgsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 666)
    (by change 666 + _ ≤ 1012;have := (fw 666).2;omega) (fw 666).1 (singleAccess
      (x := (.read,a.b.sprec+368,8)) (show reads .linuxRV a.b (a.b.sprec+368) 8 from .inl (g.spaceRead (i := 368) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 670)
    (by change 670 + _ ≤ 1012;have := (fw 670).2;omega) (fw 670).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 672)
    (by change 672 + _ ≤ 1012;have := (fw 672).2;omega) (fw 672).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 192,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) (g.frameWord (off := 192) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 674)
    (by change 674 + _ ≤ 1012;have := (fw 674).2;omega) (fw 674).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 200,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) (g.frameWord (off := 200) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 676)
    (by change 676 + _ ≤ 1012;have := (fw 676).2;omega) (fw 676).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 678)
    (by change 678 + _ ≤ 1012;have := (fw 678).2;omega) (fw 678).1 noAccess) ?_
  exact .empty

theorem payloadArgs (e : Loaded l a) (before : BeforePayload l a s q) :
    ∃ t, Path engine .linuxRV a.b (payloadArgsLog a.b) s t ∧ PayloadArgs l a t q := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have hit0 : (192,q.sent.toBitVec) ∈ cryptoSlots a q := .tail _ (.head _)
  have hit1 : (200,sendWord a.b q) ∈ cryptoSlots a q := .head _
  have data := view.cryptoWords g e.fields (fun _ fit => mappedWord fit rfl) bank (fun _ fit => mappedWord fit rfl)
  have h0 := h
  have p0 := h.atSite
  have ok0 : canRead a.b (a.b.sprec+368) 8 :=
    ⟨by decide,g.spaceAligned (i := 368) (by decide) (by decide),.inl (g.spaceRead (i := 368) (by decide))⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 24) (dst := 11) (by decide +kernel)
    (inst666 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h0.sprec 368 rfl (a.b.sprec+368) rfl ok0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have word0 : mappedBytes (mapping a s) (a.b.sprec+368) 8 = BitVec.ofNat 64 a.b.cryptoOffset :=
    data.offset
  rw [word0] at mv0 p1
  have sprec : reg s .x24 = a.b.sprec := by
    have eq : s.regs.get? .x24 = some a.b.sprec := h.sprec
    simp [reg,eq]
  let u1 := regStep l.actualEntry 666 s 11 (BitVec.ofNat 64 a.b.cryptoOffset)
  change At (a := a) l u1 670 at p1
  have h1 : Active l a u1 670 (sizeCursor a.b q) := h0.regNext p1 (by decide)
  have arg1 : HasWord u1 11 (BitVec.ofNat 64 a.b.cryptoOffset) := word_set (validReg _ (by decide)) _
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 666,fetchWidth (address l.actualEntry 666) 666,[(.read,reg s .x24+368,8)]⟩] s u1 at r0
  rw [← e.located.entry,sprec] at r0
  have dst1 : HasWord u1 10 (a.b.atByte (payloadStart a.b q)) := before.dst.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 11) (rhs := 25) (dst := 11) (by decide +kernel)
    (inst670 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ arg1 h1.arena rfl
  rw [show BitVec.ofNat 64 a.b.cryptoOffset + a.b.arena = a.b.source by rw [BitVec.add_comm];rfl] at mv1 p2
  let u2 := regStep l.actualEntry 670 u1 11 (a.b.source)
  change At (a := a) l u2 672 at p2
  have h2 : Active l a u2 672 (sizeCursor a.b q) := h1.regNext p2 (by decide)
  have arg2 : HasWord u2 11 (a.b.source) := word_set (validReg _ (by decide)) _
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 670,fetchWidth (address l.actualEntry 670) 670,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have dst2 : HasWord u2 10 (a.b.atByte (payloadStart a.b q)) := dst1.regKeep (by decide)
  have ok2 : canRead a.b (cell .linuxRV a.b 192) 8 :=
    ⟨by decide,(wordSlot g (d := 192) (by decide) (by decide)).1.2.1,bank.cellRead g hit0⟩
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 2) (dst := 5) (by decide +kernel)
    (inst672 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h2.sp 192 rfl (cell .linuxRV a.b 192) rfl ok2 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have word2 : mappedBytes (mapping a u2) (cell .linuxRV a.b 192) 8 = q.sent.toBitVec :=
    (mappedWord (bank.cellValid g hit0) rfl).trans (bank.value _ _ hit0)
  rw [word2] at mv2 p3
  let u3 := regStep l.actualEntry 672 u2 5 (q.sent.toBitVec)
  change At (a := a) l u3 674 at p3
  have h3 : Active l a u3 674 (sizeCursor a.b q) := h2.regNext p3 (by decide)
  have arg3 : HasWord u3 5 (q.sent.toBitVec) := word_set (validReg _ (by decide)) _
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 672,fetchWidth (address l.actualEntry 672) 672,[(.read,reg u2 .x2+192,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 h2.sp] at r2
  have dst3 : HasWord u3 10 (a.b.atByte (payloadStart a.b q)) := dst2.regKeep (by decide)
  have ok3 : canRead a.b (cell .linuxRV a.b 200) 8 :=
    ⟨by decide,(wordSlot g (d := 200) (by decide) (by decide)).1.2.1,bank.cellRead g hit1⟩
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 2) (dst := 28) (by decide +kernel)
    (inst674 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h3.sp 200 rfl (cell .linuxRV a.b 200) rfl ok3 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have word3 : mappedBytes (mapping a u3) (cell .linuxRV a.b 200) 8 = sendWord a.b q :=
    (mappedWord (bank.cellValid g hit1) rfl).trans (bank.value _ _ hit1)
  rw [word3] at mv3 p4
  let u4 := regStep l.actualEntry 674 u3 28 (sendWord a.b q)
  change At (a := a) l u4 676 at p4
  have h4 : Active l a u4 676 (sizeCursor a.b q) := h3.regNext p4 (by decide)
  have arg4 : HasWord u4 28 (sendWord a.b q) := word_set (validReg _ (by decide)) _
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 674,fetchWidth (address l.actualEntry 674) 674,[(.read,reg u3 .x2+200,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 h3.sp] at r3
  have dst4 : HasWord u4 10 (a.b.atByte (payloadStart a.b q)) := dst3.regKeep (by decide)
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 11) (rhs := 5) (dst := 11) (by decide +kernel)
    (inst676 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((arg2.regKeep (by decide)).regKeep (by decide)) (arg3.regKeep (by decide)) rfl
  let u5 := regStep l.actualEntry 676 u4 11 (sourceAt a.b q)
  change At (a := a) l u5 678 at p5
  have h5 : Active l a u5 678 (sizeCursor a.b q) := h4.regNext p5 (by decide)
  have arg5 : HasWord u5 11 (sourceAt a.b q) := word_set (validReg _ (by decide)) _
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 676,fetchWidth (address l.actualEntry 676) 676,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have dst5 : HasWord u5 10 (a.b.atByte (payloadStart a.b q)) := dst4.regKeep (by decide)
  obtain ⟨mv5,p6⟩ := one_add e p5 (lhs := 0) (rhs := 28) (dst := 12) (by decide +kernel)
    (inst678 u5 (e.controls _ p5.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl (arg4.regKeep (by decide)) rfl
  rw [show (0:Address)+sendWord a.b q = sendWord a.b q by simp] at mv5 p6
  let u6 := regStep l.actualEntry 678 u5 12 (sendWord a.b q)
  change At (a := a) l u6 680 at p6
  have h6 : Active l a u6 680 (sizeCursor a.b q) := h5.regNext p6 (by decide)
  have arg6 : HasWord u6 12 (sendWord a.b q) := word_set (validReg _ (by decide)) _
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 678,fetchWidth (address l.actualEntry 678) 678,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have dst6 : HasWord u6 10 (a.b.atByte (payloadStart a.b q)) := dst5.regKeep (by decide)
  exact ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append r5)))),h6,dst6,
    arg5.regKeep (by decide),arg6,m,bank,view⟩

end Quic.FramesOut.RISCV64
