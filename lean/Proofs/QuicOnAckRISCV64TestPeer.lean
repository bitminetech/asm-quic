import Proofs.QuicOnAckRISCV64PeerPointer
import Proofs.QuicOnAckRISCV64Compare

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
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

variable {origin : RAMMachine}
open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

variable {q : Request} {u : Bytes} {k : SpaceID} {z : Evidence}

def testPeerLog (b : Buffers) : List Event :=
  [⟨address b.entry 692,fetchWidth (address b.entry 692) 692,[(.read,SpaceID.evidence.ptr b+16,8)]⟩,
   ⟨address b.entry 696,fetchWidth (address b.entry 696) 696,[]⟩,
   ⟨address b.entry 698,fetchWidth (address b.entry 698) 698,[]⟩]

theorem testPeerScope (e : Loaded l a) : Scoped .linuxRV a.b (testPeerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 692)
    (by change 692 + _ ≤ 752;have := (fw 692).2;omega) (fw 692).1 (singleAccess
      (x := (.read,SpaceID.evidence.ptr a.b+16,8)) (.inl (g.priorHit .evidence)))) ?_
  refine Scoped.cons (g.observed (d := 696)
    (by change 696 + _ ≤ 752;have := (fw 696).2;omega) (fw 696).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 698)
    (by change 698 + _ ≤ 752;have := (fw 698).2;omega) (fw 698).1 noAccess) ?_
  exact .empty


theorem testPeer (e : Loaded l a) (h : Late a q u s 692 l origin)
    (ptr : HasWord s 10 (SpaceID.evidence.ptr a.b)) :
    ∃ t, Path engine .linuxRV a.b (testPeerLog a.b) s t ∧
      Late a q u t (if prior a.b u .evidence = -1 then 710 else 702) l origin := by
  have g := e.geometry
  have act := h.active
  have hit := g.priorHit .evidence
  have fit := subvalid g.state hit
  let u0 := s
  have p0 := act.atSite
  have src0 : HasWord u0 10 (SpaceID.evidence.ptr a.b) := ptr
  have base0 : reg u0 .x10 = SpaceID.evidence.ptr a.b := by
    change u0.regs.get? .x10 = some (SpaceID.evidence.ptr a.b) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (SpaceID.evidence.ptr a.b+16) 8 := ⟨by decide,g.priorAligned .evidence,.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (SpaceID.evidence.ptr a.b+16) 8 = prior a.b u .evidence :=
    (mappedWord fit rfl).trans (h.bank.prior g .evidence)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 10) (dst := 5) (by decide +kernel)
    (inst692 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 16 rfl (SpaceID.evidence.ptr a.b+16) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 692 u0 5 (prior a.b u .evidence)
  change At (origin := origin) (a := a) l u1 696 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 692,
    fetchWidth (address l.actualEntry 692) 692,[(.read,reg u0 .x10+16,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 5 (prior a.b u .evidence) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 696) p1 (src := 0) (dst := 6) (by decide +kernel)
    (inst696 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u2 := regStep l.actualEntry 696 u1 6 (-1)
  change At (origin := origin) (a := a) l u2 698 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 696,
    fetchWidth (address l.actualEntry 696) 696,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (-1) := word_set (validReg _ (by decide)) _
  have br := one_branch e p2 (lhs := 5) (rhs := 6) (target := 710) (by decide +kernel)
    (inst698 u2 (e.controls _ p2.frame).2.2)
    .eq (12) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (h1.regKeep (by decide)) h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : prior a.b u .evidence = -1
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 698 u2 (address l.actualEntry 710)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 698,
      fetchWidth (address l.actualEntry 698) 698,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 698 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 698,
      fetchWidth (address l.actualEntry 698) 698,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection

end Quic.OnAck.RISCV64
