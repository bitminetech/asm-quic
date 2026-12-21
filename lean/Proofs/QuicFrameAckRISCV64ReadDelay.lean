import Proofs.QuicFrameAckRISCV64ThroughSent
import Proofs.QuicFrameAckRISCV64Arithmetic
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64DelaySites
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
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def readDelayLog (b : Buffers) : List Event :=
  [⟨address b.entry 120,fetchWidth (address b.entry 120) 120,[(.read,workAt b 80,8)]⟩,
   ⟨address b.entry 124,fetchWidth (address b.entry 124) 124,[(.read,workAt b 72,8)]⟩,
   ⟨address b.entry 128,fetchWidth (address b.entry 128) 128,[]⟩,
   ⟨address b.entry 132,fetchWidth (address b.entry 132) 132,[(.read,b.connection+2088,8)]⟩]

theorem readDelayScope (e : Loaded l a) : Scoped .linuxRV a.b (readDelayLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 120)
    (by change 120 + _ ≤ 536;have := (fw 120).2;omega) (fw 120).1 (singleAccess
      (x := (.read,workAt a.b 80,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 80) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by change 124 + _ ≤ 536;have := (fw 124).2;omega) (fw 124).1 (singleAccess
      (x := (.read,workAt a.b 72,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 72) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 128)
    (by change 128 + _ ≤ 536;have := (fw 128).2;omega) (fw 128).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 132)
    (by change 132 + _ ≤ 536;have := (fw 132).2;omega) (fw 132).1 (singleAccess
      (x := (.read,a.b.connection+2088,8)) (.inl (g.connHit (d := 2088) (by decide) (by decide))))) ?_
  exact .empty

theorem readDelay (e : Loaded l a) {u0 : RAMMachine} {m : Bytes} {x : Packet}
    {next count raw cursor stop : Address} {ys : Slots} (valid : x.Valid a.b m)
    (act : Active l a x.q u0 120)
    (bank : Working .linuxRV a.b m (bytes a u0) (held a) ((88,next)::(80,count)::(72,raw)::ys))
    (cur : HasWord u0 18 cursor)
    (last : HasWord u0 19 stop) :
    ∃ t, Path engine .linuxRV a.b (readDelayLog a.b) u0 t ∧
      Active l a x.q t 136 ∧
      Working .linuxRV a.b m (bytes a t) (held a)
        ((80,count)::(72,raw)::ys) ∧
      HasWord t 18 cursor ∧ HasWord t 19 stop ∧ HasWord t 22 count ∧
      HasWord t 5 raw ∧ HasWord t 6 x.exponent := by
  have g := e.geometry
  have rest := bank.restrictWork (zs := (80,count)::(72,raw)::ys)
    (fun _ h => List.mem_cons_of_mem _ h)
  have p0 := act.atSite
  have loc0 : reg u0 .x26 = a.b.work := by
    have h : u0.regs.get? .x26 = some (a.b.work) := act.work
    simp [reg,h]
  have rd0 : canRead a.b (workAt a.b 80) 8 :=
    ⟨by decide,g.workAligned (d := 80) (by decide) (by decide),(.inr (.inr (.inr (.inl (g.workHit (d := 80) (by decide) (by decide))))))⟩
  have val0 : mappedBytes (mapping a u0) (workAt a.b 80) 8 = count :=
    (mappedWord (g.workFit (d := 80) (by decide)) rfl).trans (rest.work.value _ _ (by simp))
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 26) (dst := 22) (by decide +kernel)
    (inst120 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ act.work 80 rfl (workAt a.b 80) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 120 u0 22 (count)
  change At (a := a) l u1 124 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 120,
    fetchWidth (address l.actualEntry 120) 120,[(.read,reg u0 .x26+80,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc0] at r0
  have h1 : HasWord u1 22 (count) := word_set (validReg _ (by decide)) _
  have work : HasWord u1 26 a.b.work := act.work.regKeep (by decide)
  have loc1 : reg u1 .x26 = a.b.work := by
    have h : u1.regs.get? .x26 = some (a.b.work) := work
    simp [reg,h]
  have rd1 : canRead a.b (workAt a.b 72) 8 :=
    ⟨by decide,g.workAligned (d := 72) (by decide) (by decide),(.inr (.inr (.inr (.inl (g.workHit (d := 72) (by decide) (by decide))))))⟩
  have val1 : mappedBytes (mapping a u1) (workAt a.b 72) 8 = raw :=
    (mappedWord (g.workFit (d := 72) (by decide)) rfl).trans (rest.work.value _ _ (by simp))
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 26) (dst := 5) (by decide +kernel)
    (inst124 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ work 72 rfl (workAt a.b 72) rfl rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 124 u1 5 (raw)
  change At (a := a) l u2 128 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 124,
    fetchWidth (address l.actualEntry 124) 124,[(.read,reg u1 .x26+72,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,loc1] at r1
  have h2 : HasWord u2 5 (raw) := word_set (validReg _ (by decide)) _
  have conn : HasWord u2 9 a.b.connection := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact act.connection
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 9) (dst := 31) (by decide +kernel)
    (inst128 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ conn 2047 rfl
  let u3 := regStep l.actualEntry 128 u2 31 (a.b.connection+2047)
  change At (a := a) l u3 132 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 128,
    fetchWidth (address l.actualEntry 128) 128,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have loc3 : reg u3 .x31 = a.b.connection+2047 := by
    have h : u3.regs.get? .x31 = some (a.b.connection+2047) := h3
    simp [reg,h]
  have rd3 : canRead a.b (a.b.connection+2088) 8 :=
    ⟨by decide,g.connAligned (d := 2088) (by decide) (by decide),.inl (g.connHit (d := 2088) (by decide) (by decide))⟩
  have val3 : mappedBytes (mapping a u3) (a.b.connection+2088) 8 = x.exponent :=
    (mappedWord (g.exponentFit) rfl).trans (valid.delayShift g rest)
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 31) (dst := 6) (by decide +kernel)
    (inst132 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h3 41 rfl (a.b.connection+2088) (by rw [BitVec.add_assoc];rfl) rd3 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val3] at mv3 p4
  let u4 := regStep l.actualEntry 132 u3 6 (x.exponent)
  change At (a := a) l u4 136 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 132,
    fetchWidth (address l.actualEntry 132) 132,[(.read,reg u3 .x31+41,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,loc3,BitVec.add_assoc] at r3
  have h4 : HasWord u4 6 (x.exponent) := word_set (validReg _ (by decide)) _
  have n : HasWord u4 22 count := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h1
  have v : HasWord u4 5 raw := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h2
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨p4,?_,?_,?_,?_,?_,?_⟩,rest,?_,?_,n,v,h4⟩
  all_goals iterate 4 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  · exact act.ranges
  · exact cur
  · exact last

end Quic.FrameAck.RISCV64
