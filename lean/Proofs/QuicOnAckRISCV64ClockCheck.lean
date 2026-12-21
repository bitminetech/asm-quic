import Proofs.QuicOnAckRISCV64SampleGate
import Proofs.QuicOnAckTimeSet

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

def clockCheckLog (b : Buffers) : List Event :=
  [⟨address b.entry 470,fetchWidth (address b.entry 470) 470,[(.read,b.arena+208,8)]⟩,
   ⟨address b.entry 474,fetchWidth (address b.entry 474) 474,[]⟩,
   ⟨address b.entry 476,fetchWidth (address b.entry 476) 476,[]⟩]

theorem clockCheckScope (e : Loaded l a) : Scoped .linuxRV a.b (clockCheckLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 470)
    (by change 470 + _ ≤ 752;have := (fw 470).2;omega) (fw 470).1 (singleAccess
      (x := (.read,a.b.arena+208,8)) (.inl g.clockAccess))) ?_
  refine Scoped.cons (g.observed (d := 474)
    (by change 474 + _ ≤ 752;have := (fw 474).2;omega) (fw 474).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 476)
    (by change 476 + _ ≤ 752;have := (fw 476).2;omega) (fw 476).1 noAccess) ?_
  exact .empty


theorem clockCheck (e : Loaded l a) (h : Sweep l a q k m u z s 470) :
    ∃ t, Path engine .linuxRV a.b (clockCheckLog a.b) s t ∧
      Sweep l a q k m u z t (if receivedAt a.b u = -1 then 518 else 480) ∧
      HasWord t 5 (receivedAt a.b u) := by
  have act := h.active
  let u0 := s
  have g := e.geometry
  have hit := g.clockAccess
  have fit := subvalid g.state hit
  have p0 := act.atSite
  have src0 : HasWord u0 25 (a.b.arena) := act.arena
  have base0 : reg u0 .x25 = a.b.arena := by
    change u0.regs.get? .x25 = some (a.b.arena) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (a.b.arena+208) 8 := ⟨by decide,g.clockAligned,.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (a.b.arena+208) 8 = receivedAt a.b u :=
    (mappedWord fit rfl).trans (h.bank.stateWord g hit)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 25) (dst := 5) (by decide +kernel)
    (inst470 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 208 rfl (a.b.arena+208) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 470 u0 5 (receivedAt a.b u)
  change At (a := a) l u1 474 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 470,
    fetchWidth (address l.actualEntry 470) 470,[(.read,reg u0 .x25+208,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 5 (receivedAt a.b u) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 474) p1 (src := 0) (dst := 6) (by decide +kernel)
    (inst474 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u2 := regStep l.actualEntry 474 u1 6 (-1)
  change At (a := a) l u2 476 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 474,
    fetchWidth (address l.actualEntry 474) 474,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (-1) := word_set (validReg _ (by decide)) _
  have now : HasWord u2 5 (receivedAt a.b u) := by apply HasWord.regKeep _ (by decide);exact h1
  have br := one_branch e p2 (lhs := 5) (rhs := 6) (target := 518) (by decide +kernel)
    (inst476 u2 (e.controls _ p2.frame).2.2)
    .eq (42) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    now h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : receivedAt a.b u = -1
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 476 u2 (address l.actualEntry 518)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 476,
      fetchWidth (address l.actualEntry 476) 476,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,jump_keeps now (by decide) (by decide)⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.batch
    · exact h.selected
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 476 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 476,
      fetchWidth (address l.actualEntry 476) 476,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,skip_keeps now (by decide) (by decide)⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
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
