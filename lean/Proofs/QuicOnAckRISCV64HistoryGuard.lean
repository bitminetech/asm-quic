import Proofs.QuicOnAckRISCV64Sweep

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

def sentBaseLog (b : Buffers) : List Event :=
  [⟨address b.entry 140,fetchWidth (address b.entry 140) 140,[]⟩,
   ⟨address b.entry 144,fetchWidth (address b.entry 144) 144,[(.read,b.connection+2192,8)]⟩,
   ⟨address b.entry 148,fetchWidth (address b.entry 148) 148,[]⟩]

theorem sentBaseScope (e : Loaded l a) : Scoped .linuxRV a.b (sentBaseLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 140)
    (by change 140 + _ ≤ 752;have := (fw 140).2;omega) (fw 140).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 144)
    (by change 144 + _ ≤ 752;have := (fw 144).2;omega) (fw 144).1 (singleAccess
      (x := (.read,a.b.connection+2192,8)) (.inl (g.connHit (d := 2192) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by change 148 + _ ≤ 752;have := (fw 148).2;omega) (fw 148).1 noAccess) ?_
  exact .empty

theorem sentBase (e : Loaded l a) (h : Sweep l a q k m u z s 140) :
    ∃ t, Path engine .linuxRV a.b (sentBaseLog a.b) s t ∧
      Sweep l a q k m u z t (if sent a.b u = 0 then 272 else 152) ∧ HasWord t 5 (sent a.b u) := by
  have act := h.active
  let u0 := s
  have p0 := act.atSite
  have g := e.geometry
  have hit := g.connHit (d := 2192) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  obtain ⟨mv0,p1⟩ := one_addi e (off := 140) p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst140 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.connection 2047 rfl
  let u1 := regStep l.actualEntry 140 u0 31 (a.b.connection+2047)
  change At (a := a) l u1 144 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 140,
    fetchWidth (address l.actualEntry 140) 140,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have src1 : HasWord u1 31 (a.b.connection+2047) := h1
  have base1 : reg u1 .x31 = a.b.connection+2047 := by
    change u1.regs.get? .x31 = some (a.b.connection+2047) at src1
    simp [reg,src1]
  have rd1 : canRead a.b (a.b.connection+2192) 8 := ⟨by decide,g.connAligned (d := 2192) (by decide) (by decide),.inl hit⟩
  have val1 : mappedBytes (mapping a u1) (a.b.connection+2192) 8 = sent a.b u :=
    (mappedWord fit rfl).trans (h.bank.field g (d := 2192) (by decide))
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 31) (dst := 5) (by decide +kernel)
    (inst144 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src1 145 rfl (a.b.connection+2192) (by rw [BitVec.add_assoc];rfl) rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 144 u1 5 (sent a.b u)
  change At (a := a) l u2 148 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 144,
    fetchWidth (address l.actualEntry 144) 144,[(.read,reg u1 .x31+145,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,base1,BitVec.add_assoc] at r1
  have h2 : HasWord u2 5 (sent a.b u) := word_set (validReg _ (by decide)) _
  have br := one_branch e p2 (lhs := 5) (rhs := 0) (target := 272) (by decide +kernel)
    (inst148 u2 (e.controls _ p2.frame).2.2)
    .eq (124) _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : sent a.b u = 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 148 u2 (address l.actualEntry 272)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 148,
      fetchWidth (address l.actualEntry 148) 148,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,jump_keeps h2 (by decide) (by decide)⟩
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
    let t := skipStep l.actualEntry 148 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 148,
      fetchWidth (address l.actualEntry 148) 148,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,skip_keeps h2 (by decide) (by decide)⟩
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

def rowCountLog (b : Buffers) : List Event :=
  [⟨address b.entry 176,fetchWidth (address b.entry 176) 176,[]⟩]

theorem rowCountScope (e : Loaded l a) : Scoped .linuxRV a.b (rowCountLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 176)
    (by change 176 + _ ≤ 752;have := (fw 176).2;omega) (fw 176).1 noAccess) ?_
  exact .empty

theorem rowCount (e : Loaded l a) (h : Walking l a q k m u z v n s 176) :
    ∃ t, Path engine .linuxRV a.b (rowCountLog a.b) s t ∧
      Walking l a q k m u z v n t (if n = 0 then 272 else 180) := by
  have act := h.sweep.active
  let u0 := s
  have p0 := act.atSite
  have br := one_branch e p0 (lhs := 6) (rhs := 0) (target := 272) (by decide +kernel)
    (inst176 u0 (e.controls _ p0.frame).2.2)
    .eq (96) _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h.left rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : n = 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 176 u0 (address l.actualEntry 272)
    have r0 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 176,
      fetchWidth (address l.actualEntry 176) 176,[]⟩] u0 t at r0
    rw [← e.located.entry] at r0
    refine ⟨t,r0,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.sweep.batch
    · exact h.sweep.selected
    · exact h.ptr
    · exact h.left
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 176 u0
    have r0 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 176,
      fetchWidth (address l.actualEntry 176) 176,[]⟩] u0 t at r0
    rw [← e.located.entry] at r0
    refine ⟨t,r0,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.sweep.batch
    · exact h.sweep.selected
    · exact h.ptr
    · exact h.left

end Quic.OnAck.RISCV64
