import Proofs.QuicOnAckRISCV64GetSlot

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

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

theorem upper310 (e : Loaded l a) (h : At (origin := origin) (a := a) l s 310) :
    Runs a [observe (address l.actualEntry 310) 310 s] s
        (regStep l.actualEntry 310 s 6 16777216) ∧
      At (origin := origin) (a := a) l (regStep l.actualEntry 310 s 6 16777216) 314 := by
  apply one_reg e h (by decide +kernel) (inst310 s (e.controls _ h.frame).2.2)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (instruction.UTYPE (4096,r 6,.LUI))) =
      .UTYPE (4096,r 6,.LUI) := rfl
  change (executeLeaf (.UTYPE (4096,r 6,.LUI))).run _ = _
  unfold executeLeaf
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 6 (validReg _ (by decide)) _]
  rfl

def retireFlagLog (b : Buffers) (v : Address) : List Event :=
  [⟨address b.entry 306,fetchWidth (address b.entry 306) 306,[(.read,v+16,8)]⟩,
   ⟨address b.entry 310,fetchWidth (address b.entry 310) 310,[]⟩,
   ⟨address b.entry 314,fetchWidth (address b.entry 314) 314,[]⟩,
   ⟨address b.entry 318,fetchWidth (address b.entry 318) 318,[]⟩]

theorem retireFlagScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped .linuxRV a.b (retireFlagLog a.b v) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 306)
    (by change 306 + _ ≤ 752;have := (fw 306).2;omega) (fw 306).1 (singleAccess
      (x := (.read,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 310)
    (by change 310 + _ ≤ 752;have := (fw 310).2;omega) (fw 310).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 314)
    (by change 314 + _ ≤ 752;have := (fw 314).2;omega) (fw 314).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 318)
    (by change 318 + _ ≤ 752;have := (fw 318).2;omega) (fw 318).1 noAccess) ?_
  exact .empty

theorem retireFlag (e : Loaded l a) (h : Indexed (origin := origin) l a q k m u z n s 306)
    (ptr : HasWord s 10 v) (data : RowData a.b u v row) :
    ∃ t, Path engine .linuxRV a.b (retireFlagLog a.b v) s t ∧
      Indexed (origin := origin) l a q k m u z n t (if row.info &&& 16777216 = 0 then 274 else 322) ∧
      HasWord t 10 v ∧ HasWord t 5 row.info := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 := act.atSite
  have src0 : HasWord u0 10 (v) := ptr
  have base0 : reg u0 .x10 = v := by
    change u0.regs.get? .x10 = some (v) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (v+16) 8 := ⟨by decide,data.align g (d := 16) (by decide) (by decide),.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (v+16) 8 = row.info :=
    (mappedWord fit rfl).trans ((h.sweep.bank.stateWord g hit).trans data.info)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 10) (dst := 5) (by decide +kernel)
    (inst306 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 16 rfl (v+16) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 306 u0 5 (row.info)
  change At (origin := origin) (a := a) l u1 310 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 306,
    fetchWidth (address l.actualEntry 306) 306,[(.read,reg u0 .x10+16,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 5 (row.info) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := upper310 e p1
  let u2 := regStep l.actualEntry 310 u1 6 (16777216)
  change At (origin := origin) (a := a) l u2 314 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 310,
    fetchWidth (address l.actualEntry 310) 310,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (16777216) := word_set (validReg _ (by decide)) _
  have inf : HasWord u2 5 row.info := h1.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_and e p2 (lhs := 5) (rhs := 6) (dst := 6) (by decide +kernel)
    (inst314 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ inf h2 rfl
  let u3 := regStep l.actualEntry 314 u2 6 (row.info &&& 16777216)
  change At (origin := origin) (a := a) l u3 318 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 314,
    fetchWidth (address l.actualEntry 314) 314,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 6 (row.info &&& 16777216) := word_set (validReg _ (by decide)) _
  have br := one_branch e p3 (lhs := 6) (rhs := 0) (target := 274) (by decide +kernel)
    (inst318 u3 (e.controls _ p3.frame).2.2)
    .eq (-44) _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h3 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : row.info &&& 16777216 = 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 318 u3 (address l.actualEntry 274)
    have r3 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 318,
      fetchWidth (address l.actualEntry 318) 318,[]⟩] u3 t at r3
    rw [← e.located.entry] at r3
    refine ⟨t,r0.append (r1.append (r2.append r3)),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_⟩,
      ?_,jump_keeps (inf.regKeep (by decide)) (by decide) (by decide)⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 3 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.sweep.batch
    · exact h.sweep.selected
    · exact h.index
    · exact ptr
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 318 u3
    have r3 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 318,
      fetchWidth (address l.actualEntry 318) 318,[]⟩] u3 t at r3
    rw [← e.located.entry] at r3
    refine ⟨t,r0.append (r1.append (r2.append r3)),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_⟩,
      ?_,skip_keeps (inf.regKeep (by decide)) (by decide) (by decide)⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 3 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.sweep.batch
    · exact h.sweep.selected
    · exact h.index
    · exact ptr

theorem upper580 (e : Loaded l a) (h : At (origin := origin) (a := a) l s 580) :
    Runs a [observe (address l.actualEntry 580) 580 s] s
        (regStep l.actualEntry 580 s 6 134217728) ∧
      At (origin := origin) (a := a) l (regStep l.actualEntry 580 s 6 134217728) 584 := by
  apply one_reg e h (by decide +kernel) (inst580 s (e.controls _ h.frame).2.2)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (instruction.UTYPE (32768,r 6,.LUI))) =
      .UTYPE (32768,r 6,.LUI) := rfl
  change (executeLeaf (.UTYPE (32768,r 6,.LUI))).run _ = _
  unfold executeLeaf
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 6 (validReg _ (by decide)) _]
  rfl

def growthFlagLog (b : Buffers) (v : Address) : List Event :=
  [⟨address b.entry 576,fetchWidth (address b.entry 576) 576,[(.read,v+16,8)]⟩,
   ⟨address b.entry 580,fetchWidth (address b.entry 580) 580,[]⟩,
   ⟨address b.entry 584,fetchWidth (address b.entry 584) 584,[]⟩,
   ⟨address b.entry 588,fetchWidth (address b.entry 588) 588,[]⟩]

theorem growthFlagScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped .linuxRV a.b (growthFlagLog a.b v) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 576)
    (by change 576 + _ ≤ 752;have := (fw 576).2;omega) (fw 576).1 (singleAccess
      (x := (.read,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 580)
    (by change 580 + _ ≤ 752;have := (fw 580).2;omega) (fw 580).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 584)
    (by change 584 + _ ≤ 752;have := (fw 584).2;omega) (fw 584).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 588)
    (by change 588 + _ ≤ 752;have := (fw 588).2;omega) (fw 588).1 noAccess) ?_
  exact .empty

theorem growthFlag (e : Loaded l a) (h : Indexed (origin := origin) l a q k m u z n s 576)
    (ptr : HasWord s 10 v) (data : RowData a.b u v row) :
    ∃ t, Path engine .linuxRV a.b (growthFlagLog a.b v) s t ∧
      Indexed (origin := origin) l a q k m u z n t (if row.info &&& 134217728 = 0 then 544 else 592) ∧
      HasWord t 10 v ∧ HasWord t 5 row.info ∧ HasWord t 6 134217728 := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 := act.atSite
  have src0 : HasWord u0 10 (v) := ptr
  have base0 : reg u0 .x10 = v := by
    change u0.regs.get? .x10 = some (v) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (v+16) 8 := ⟨by decide,data.align g (d := 16) (by decide) (by decide),.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (v+16) 8 = row.info :=
    (mappedWord fit rfl).trans ((h.sweep.bank.stateWord g hit).trans data.info)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 10) (dst := 5) (by decide +kernel)
    (inst576 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 16 rfl (v+16) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 576 u0 5 (row.info)
  change At (origin := origin) (a := a) l u1 580 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 576,
    fetchWidth (address l.actualEntry 576) 576,[(.read,reg u0 .x10+16,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 5 (row.info) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := upper580 e p1
  let u2 := regStep l.actualEntry 580 u1 6 (134217728)
  change At (origin := origin) (a := a) l u2 584 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 580,
    fetchWidth (address l.actualEntry 580) 580,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (134217728) := word_set (validReg _ (by decide)) _
  have inf : HasWord u2 5 row.info := h1.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_and e p2 (lhs := 5) (rhs := 6) (dst := 7) (by decide +kernel)
    (inst584 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ inf h2 rfl
  let u3 := regStep l.actualEntry 584 u2 7 (row.info &&& 134217728)
  change At (origin := origin) (a := a) l u3 588 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 584,
    fetchWidth (address l.actualEntry 584) 584,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 7 (row.info &&& 134217728) := word_set (validReg _ (by decide)) _
  have br := one_branch e p3 (lhs := 7) (rhs := 0) (target := 544) (by decide +kernel)
    (inst588 u3 (e.controls _ p3.frame).2.2)
    .eq (-44) _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h3 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : row.info &&& 134217728 = 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 588 u3 (address l.actualEntry 544)
    have r3 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 588,
      fetchWidth (address l.actualEntry 588) 588,[]⟩] u3 t at r3
    rw [← e.located.entry] at r3
    refine ⟨t,r0.append (r1.append (r2.append r3)),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_⟩,
      ?_,jump_keeps (inf.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (h2.regKeep (by decide)) (by decide) (by decide)⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 3 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.sweep.batch
    · exact h.sweep.selected
    · exact h.index
    · exact ptr
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 588 u3
    have r3 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 588,
      fetchWidth (address l.actualEntry 588) 588,[]⟩] u3 t at r3
    rw [← e.located.entry] at r3
    refine ⟨t,r0.append (r1.append (r2.append r3)),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_⟩,
      ?_,skip_keeps (inf.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (h2.regKeep (by decide)) (by decide) (by decide)⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 3 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.sweep.batch
    · exact h.sweep.selected
    · exact h.index
    · exact ptr

end Quic.OnAck.RISCV64
