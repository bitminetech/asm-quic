import Proofs.QuicFrameAckRISCV64ThroughSpace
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

def sentLog (k : SpaceID) (b : Buffers) : List Event :=
  [⟨address b.entry 104,fetchWidth (address b.entry 104) 104,[(.read,cell .linuxRV b 184,8)]⟩,
   ⟨address b.entry 106,fetchWidth (address b.entry 106) 106,[]⟩,
   ⟨address b.entry 108,fetchWidth (address b.entry 108) 108,[(.read,b.connection+k.offset+8,8)]⟩,
   ⟨address b.entry 112,fetchWidth (address b.entry 112) 112,[(.read,workAt b 64,8)]⟩,
   ⟨address b.entry 116,fetchWidth (address b.entry 116) 116,[]⟩]

theorem sentScope (k : SpaceID) (e : Loaded l a) : Scoped .linuxRV a.b (sentLog k a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 104)
    (by change 104 + _ ≤ 536;have := (fw 104).2;omega) (fw 104).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 184,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 184) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 106)
    (by change 106 + _ ≤ 536;have := (fw 106).2;omega) (fw 106).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 108)
    (by change 108 + _ ≤ 536;have := (fw 108).2;omega) (fw 108).1 (singleAccess
      (x := (.read,a.b.connection+k.offset+8,8)) (.inl (k.nextHit g)))) ?_
  refine Scoped.cons (g.observed (d := 112)
    (by change 112 + _ ≤ 536;have := (fw 112).2;omega) (fw 112).1 (singleAccess
      (x := (.read,workAt a.b 64,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 64) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by change 116 + _ ≤ 536;have := (fw 116).2;omega) (fw 116).1 noAccess) ?_
  exact .empty

theorem sent (e : Loaded l a) {u0 : RAMMachine} {m : Bytes} {q : Input} {k : SpaceID}
    {largest nextPN cursor stop : Address} {ys : Slots}
    (act : Active l a q u0 104)
    (bank : Working .linuxRV a.b m (bytes a u0) ((184,k.offset)::held a) ys)
    (word : (64,largest) ∈ ys)
    (pn : wordAt (bytes a u0) (a.b.connection+k.offset+8) = nextPN)
    (cur : HasWord u0 18 cursor)
    (last : HasWord u0 19 stop) :
    ∃ t, Path engine .linuxRV a.b (sentLog k a.b) u0 t ∧
      Active l a q t (if nextPN.toNat ≤ largest.toNat then 480 else 120) ∧
      bytes a t = bytes a u0 ∧
      HasWord t 18 cursor ∧ HasWord t 19 stop := by
  have g := e.geometry
  have offset : wordAt (bytes a u0) (cell .linuxRV a.b 184) = k.offset :=
    bank.bank.value _ _ List.mem_cons_self
  have val : wordAt (bytes a u0) (workAt a.b 64) = largest := bank.work.value _ _ word
  have p0 := act.atSite
  have loc0 : reg u0 .x2 = a.b.fp .linuxRV := by
    have h : u0.regs.get? .x2 = some (a.b.fp .linuxRV) := act.sp
    simp [reg,h]
  have rd0 : canRead a.b (cell .linuxRV a.b 184) 8 :=
    ⟨by decide,g.cellAlign (d := 184) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 184) (by decide) (by decide))))))⟩
  have val0 : mappedBytes (mapping a u0) (cell .linuxRV a.b 184) 8 = k.offset :=
    (mappedWord (g.frameFit (d := 184) (by decide)) rfl).trans offset
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst104 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ act.sp 184 rfl (cell .linuxRV a.b 184) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 104 u0 10 (k.offset)
  change At (a := a) l u1 106 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 104,
    fetchWidth (address l.actualEntry 104) 104,[(.read,reg u0 .x2+184,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc0] at r0
  have h1 : HasWord u1 10 (k.offset) := word_set (validReg _ (by decide)) _
  have conn : HasWord u1 9 a.b.connection := act.connection.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 10) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst106 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 conn rfl
  rw [BitVec.add_comm k.offset a.b.connection] at mv1 p2
  let u2 := regStep l.actualEntry 106 u1 10 (a.b.connection+k.offset)
  change At (a := a) l u2 108 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 106,
    fetchWidth (address l.actualEntry 106) 106,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 10 (a.b.connection+k.offset) := word_set (validReg _ (by decide)) _
  have loc2 : reg u2 .x10 = a.b.connection+k.offset := by
    have h : u2.regs.get? .x10 = some (a.b.connection+k.offset) := h2
    simp [reg,h]
  have rd2 : canRead a.b (a.b.connection+k.offset+8) 8 :=
    ⟨by decide,k.nextAlign g,.inl (k.nextHit g)⟩
  have val2 : mappedBytes (mapping a u2) (a.b.connection+k.offset+8) 8 = nextPN :=
    (mappedWord (k.nextFit g) rfl).trans pn
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 10) (dst := 6) (by decide +kernel)
    (inst108 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h2 8 rfl (a.b.connection+k.offset+8) rfl rd2 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val2] at mv2 p3
  let u3 := regStep l.actualEntry 108 u2 6 (nextPN)
  change At (a := a) l u3 112 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 108,
    fetchWidth (address l.actualEntry 108) 108,[(.read,reg u2 .x10+8,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,loc2] at r2
  have h3 : HasWord u3 6 (nextPN) := word_set (validReg _ (by decide)) _
  have work : HasWord u3 26 a.b.work := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact act.work
  have loc3 : reg u3 .x26 = a.b.work := by
    have h : u3.regs.get? .x26 = some (a.b.work) := work
    simp [reg,h]
  have rd3 : canRead a.b (workAt a.b 64) 8 :=
    ⟨by decide,g.workAligned (d := 64) (by decide) (by decide),(.inr (.inr (.inr (.inl (g.workHit (d := 64) (by decide) (by decide))))))⟩
  have val3 : mappedBytes (mapping a u3) (workAt a.b 64) 8 = largest :=
    (mappedWord (g.workFit (d := 64) (by decide)) rfl).trans val
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 26) (dst := 5) (by decide +kernel)
    (inst112 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ work 64 rfl (workAt a.b 64) rfl rd3 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val3] at mv3 p4
  let u4 := regStep l.actualEntry 112 u3 5 (largest)
  change At (a := a) l u4 116 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 112,
    fetchWidth (address l.actualEntry 112) 112,[(.read,reg u3 .x26+64,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,loc3] at r3
  have h4 : HasWord u4 5 (largest) := word_set (validReg _ (by decide)) _
  have hi : HasWord u4 6 nextPN := h3.regKeep (by decide)
  have br := one_branch e p4 (lhs := 5) (rhs := 6) (target := 480) (by decide +kernel)
    (inst116 u4 (e.controls _ p4.frame).2.2)
    .ge 364 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h4 hi rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : nextPN.toNat ≤ largest.toNat
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 116 u4 (address l.actualEntry 480)
    have r4 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 116,
      fetchWidth (address l.actualEntry 116) 116,[]⟩] u4 t at r4
    rw [← e.located.entry] at r4
    refine ⟨t,r0.append (r1.append (r2.append (r3.append (r4)))),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      iterate 4 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact cur
    · exact last
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 116 u4
    have r4 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 116,
      fetchWidth (address l.actualEntry 116) 116,[]⟩] u4 t at r4
    rw [← e.located.entry] at r4
    refine ⟨t,r0.append (r1.append (r2.append (r3.append (r4)))),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      iterate 4 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact cur
    · exact last

end Quic.FrameAck.RISCV64
