import Proofs.QuicOnAckRISCV64GrowthLoop
import Proofs.QuicOnAckTrim
import Proofs.QuicOnAckRISCV64TimerSites

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat}

structure TidyRegs (a : Invocation) (ring : Ring) (s : RAMMachine) : Prop where
  metadata : HasWord s 10 (a.b.connection+2200)
  records : HasWord s 11 (recordBase a.b ring)

def prepareTidyLog (b : Buffers) : List Event :=
  [⟨address b.entry 638,fetchWidth (address b.entry 638) 638,[]⟩,
   ⟨address b.entry 642,fetchWidth (address b.entry 642) 642,[(.read,b.connection+2192,8)]⟩,
   ⟨address b.entry 646,fetchWidth (address b.entry 646) 646,[]⟩,
   ⟨address b.entry 650,fetchWidth (address b.entry 650) 650,[]⟩]

theorem prepareTidyScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareTidyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 638)
    (by change 638 + _ ≤ 752;have := (fw 638).2;omega) (fw 638).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 642)
    (by change 642 + _ ≤ 752;have := (fw 642).2;omega) (fw 642).1 (singleAccess
      (x := (.read,a.b.connection+2192,8)) (.inl (g.connHit (d := 2192) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 646)
    (by change 646 + _ ≤ 752;have := (fw 646).2;omega) (fw 646).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 650)
    (by change 650 + _ ≤ 752;have := (fw 650).2;omega) (fw 650).1 noAccess) ?_
  exact .empty


theorem prepareTidy {origin : RAMMachine} (e : Loaded l a)
    (h : Sweep (origin := origin) l a q k m u z s 638) (view : RingView a.b u ring count) :
    ∃ t, Path engine .linuxRV a.b (prepareTidyLog a.b) s t ∧
      Sweep (origin := origin) l a q k m u z t 652 ∧ TidyRegs a ring t := by
  have g := e.geometry
  have act := h.active
  have hit := g.connHit (d := 2192) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 638) p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst638 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.connection 2047 rfl
  let u1 := regStep l.actualEntry 638 u0 31 (a.b.connection+2047)
  change At (origin := origin) (a := a) l u1 642 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 638,
    fetchWidth (address l.actualEntry 638) 638,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have src1 : HasWord u1 31 (a.b.connection+2047) := h1
  have base1 : reg u1 .x31 = a.b.connection+2047 := by
    change u1.regs.get? .x31 = some (a.b.connection+2047) at src1
    simp [reg,src1]
  have rd1 : canRead a.b (a.b.connection+2192) 8 := ⟨by decide,g.connAligned (d := 2192) (by decide) (by decide),.inl hit⟩
  have val1 : mappedBytes (mapping a u1) (a.b.connection+2192) 8 = sent a.b u :=
    (mappedWord fit rfl).trans (h.bank.stateWord g hit)
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 31) (dst := 11) (by decide +kernel)
    (inst642 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src1 145 rfl (a.b.connection+2192) (by rw [BitVec.add_assoc];rfl) rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 642 u1 11 (sent a.b u)
  change At (origin := origin) (a := a) l u2 646 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 642,
    fetchWidth (address l.actualEntry 642) 642,[(.read,reg u1 .x31+145,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,base1,BitVec.add_assoc] at r1
  have h2 : HasWord u2 11 (sent a.b u) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_addi e (off := 646) p2 (src := 31) (dst := 10) (by decide +kernel)
    (inst646 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (h1.regKeep (by decide)) 153 rfl
  let u3 := regStep l.actualEntry 646 u2 10 (a.b.connection+2047+153)
  change At (origin := origin) (a := a) l u3 650 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 646,
    fetchWidth (address l.actualEntry 646) 646,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 10 (a.b.connection+2047+153) := word_set (validReg _ (by decide)) _
  have records : HasWord u3 11 (sent a.b u) := h2.regKeep (by decide)
  have arena : HasWord u3 25 a.b.arena := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact act.arena
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 11) (rhs := 25) (dst := 11) (by decide +kernel)
    (inst650 u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ records arena rfl
  rw [BitVec.add_comm (sent a.b u),view.records] at mv3 p4
  let u4 := regStep l.actualEntry 650 u3 11 (recordBase a.b ring)
  change At (origin := origin) (a := a) l u4 652 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 650,
    fetchWidth (address l.actualEntry 650) 650,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 11 (recordBase a.b ring) := word_set (validReg _ (by decide)) _
  rw [BitVec.add_assoc] at h3
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨⟨p4,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,
    ⟨h3.regKeep (by decide),h4⟩⟩
  all_goals iterate 4 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.batch
  · exact h.selected

end Quic.OnAck.RISCV64
