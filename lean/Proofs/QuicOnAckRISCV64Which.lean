import Proofs.QuicOnAckRISCV64Trailer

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

def whichLog (b : Buffers) (v : Address) : List Event :=
  [⟨address b.entry 180,fetchWidth (address b.entry 180) 180,[(.read,v+16,8)]⟩,
   ⟨address b.entry 184,fetchWidth (address b.entry 184) 184,[]⟩,
   ⟨address b.entry 188,fetchWidth (address b.entry 188) 188,[]⟩]

theorem whichScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped .linuxRV a.b (whichLog a.b v) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 180)
    (by change 180 + _ ≤ 752;have := (fw 180).2;omega) (fw 180).1 (singleAccess
      (x := (.read,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 184)
    (by change 184 + _ ≤ 752;have := (fw 184).2;omega) (fw 184).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 188)
    (by change 188 + _ ≤ 752;have := (fw 188).2;omega) (fw 188).1 noAccess) ?_
  exact .empty

theorem which (e : Loaded l a) (h : Walking l a q k m u z v n s 180) (data : RowData a.b u v row) :
    ∃ t, Path engine .linuxRV a.b (whichLog a.b v) s t ∧
      Walking l a q k m u z v n t (if row.space ≠ q.space then 266 else 192) ∧ HasWord t 7 row.info := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 := act.atSite
  have src0 : HasWord u0 5 (v) := h.ptr
  have base0 : reg u0 .x5 = v := by
    change u0.regs.get? .x5 = some (v) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (v+16) 8 := ⟨by decide,data.align g (d := 16) (by decide) (by decide),.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (v+16) 8 = row.info :=
    (mappedWord fit rfl).trans ((h.sweep.bank.stateWord g hit).trans data.info)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 5) (dst := 7) (by decide +kernel)
    (inst180 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 16 rfl (v+16) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 180 u0 7 (row.info)
  change At (a := a) l u1 184 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 180,
    fetchWidth (address l.actualEntry 180) 180,[(.read,reg u0 .x5+16,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 7 (row.info) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e (off := 184) p1 (src := 7) (dst := 28) (by decide +kernel)
    (inst184 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 3 rfl
  let u2 := regStep l.actualEntry 184 u1 28 (row.space)
  change At (a := a) l u2 188 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 184,
    fetchWidth (address l.actualEntry 184) 184,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 28 (row.space) := word_set (validReg _ (by decide)) _
  have space : HasWord u2 18 q.space := (act.space.regKeep (by decide)).regKeep (by decide)
  have br := one_branch e p2 (lhs := 28) (rhs := 18) (target := 266) (by decide +kernel)
    (inst188 u2 (e.controls _ p2.frame).2.2)
    .ne (78) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h2 space rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : row.space ≠ q.space
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 188 u2 (address l.actualEntry 266)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 188,
      fetchWidth (address l.actualEntry 188) 188,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_,?_⟩,
      jump_keeps (h1.regKeep (by decide)) (by decide) (by decide)⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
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
    let t := skipStep l.actualEntry 188 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 188,
      fetchWidth (address l.actualEntry 188) 188,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_,?_⟩,
      skip_keeps (h1.regKeep (by decide)) (by decide) (by decide)⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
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
