import Proofs.QuicStreamTellRISCV64FitSites

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

def roomResumePC : NoticeSite → Nat
  | .opened => 94
  | .data => 224
  | .fin => 460
  | .reset => 548
  | .ack => 648

def roomComparePC : NoticeSite → Nat
  | .opened => 96
  | .data => 226
  | .fin => 462
  | .reset => 550
  | .ack => 650

def roomBranchPC : NoticeSite → Nat
  | .opened => 100
  | .data => 230
  | .fin => 464
  | .reset => 554
  | .ack => 654

def roomFitsPC : NoticeSite → Nat
  | .opened => 104
  | .data => 234
  | .fin => 468
  | .reset => 558
  | .ack => 658

def requiredSpace : NoticeSite → Nat
  | .opened => 40
  | .data => 40
  | .fin => 24
  | .reset => 32
  | .ack => 32

def fitLog (b : Buffers) (j : NoticeSite) : List Event :=
  [⟨address b.entry (roomResumePC j),fetchWidth (address b.entry (roomResumePC j)) (roomResumePC j),[(.read,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry (roomComparePC j),fetchWidth (address b.entry (roomComparePC j)) (roomComparePC j),[]⟩,
   ⟨address b.entry (roomBranchPC j),fetchWidth (address b.entry (roomBranchPC j)) (roomBranchPC j),[]⟩]

theorem fitScope (e : Loaded l a) (j : NoticeSite) : Scoped .linuxRV a.b (fitLog a.b j) := by
  have g := e.geometry
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧
      fetchWidth (address a.b.entry d) d ≤ 4 := by unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := roomResumePC j)
    (by
      change _ ≤ 900
      have := (fw (roomResumePC j)).2
      have : roomResumePC j ≤ 660 := by cases j <;> decide
      omega) (fw (roomResumePC j)).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 112,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 112) 8 from
        .inr (.inr (.inr (g.frameRead (d := 112) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := roomComparePC j)
    (by
      change _ ≤ 900
      have := (fw (roomComparePC j)).2
      have : roomComparePC j ≤ 660 := by cases j <;> decide
      omega) (fw (roomComparePC j)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := roomBranchPC j)
    (by
      change _ ≤ 900
      have := (fw (roomBranchPC j)).2
      have : roomBranchPC j ≤ 660 := by cases j <;> decide
      omega) (fw (roomBranchPC j)).1 noAccess) ?_
  exact .empty

theorem fitPath {v : Address} (e : Loaded l a)
    (act : Active l a s (callOffset j.roomCall + 4))
    (cellValue : wordAt (bytes a s) (cell .linuxRV a.b (sharedOffset .linuxRV)) = v) :
    ∃ t, Path engine .linuxRV a.b (fitLog a.b j) s t ∧
      Active l a t (if v.toNat < requiredSpace j then 862 else roomFitsPC j) ∧
      bytes a t = bytes a s ∧ HasWord t 10 v ∧
      (∀ v, HasWord s 19 v → HasWord t 19 v) ∧ (∀ v, HasWord s 20 v → HasWord t 20 v) := by
  have g := e.geometry
  have slot : wordAt (bytes a s) (cell .linuxRV a.b 112) = v := by
    exact cellValue
  have rd : canRead a.b (cell .linuxRV a.b 112) 8 :=
    ⟨by decide,g.cellAligned (d := 112) (by decide) (by decide),
      .inr (.inr (.inr (g.frameRead (d := 112) (by decide) (by decide))))⟩
  have value : mappedBytes (mapping a s) (cell .linuxRV a.b 112) 8 = v :=
    (mappedWord (g.frameFit (d := 112) (by decide)) rfl).trans slot
  have add : reg s .x2 + 112 = cell .linuxRV a.b 112 := by
    have sp : s.regs.get? .x2 = some (a.b.fp .linuxRV) := act.sp
    simp [reg,sp,cell]
  cases j
  · have p0 : At (a := a) l s 94 := act.atSite
    obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
      (inst94 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ act.sp 112 rfl (cell .linuxRV a.b 112) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv0 p1
    let u1 := regStep l.actualEntry 94 s 10 v
    change At (a := a) l u1 96 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 94,fetchWidth (address l.actualEntry 94) 94,
      [(.read,reg s .x2+112,8)]⟩] s u1 at r0
    rw [← e.located.entry,add] at r0
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
      (inst96 u1 (e.controls _ p1.frame).2.2) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 40 rfl
    let u2 := regStep l.actualEntry 96 u1 5 40
    change At (a := a) l u2 100 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 96,fetchWidth (address l.actualEntry 96) 96,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u1 10 v := word_set (validReg _ (by decide)) _
    have h2 : HasWord u2 10 v := h1.regKeep (by decide)
    have h3 : HasWord u2 5 40 := word_set (validReg _ (by decide)) _
    have br := one_bltu e p2 (lhs := 10) (rhs := 5) (target := 862) (by decide +kernel)
      (inst100 u2 (e.controls _ p2.frame).2.2)
      762 v 40 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h2 h3 rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    simp only [decide_eq_true_eq,show (40 : Address).toNat = 40 from rfl] at br
    simp only [show requiredSpace .opened = 40 from rfl]
    by_cases lt : v.toNat < 40
    · rw [if_pos lt,if_pos lt] at br
      rw [if_pos lt]
      let u3 := jumpStep l.actualEntry 100 u2 (address l.actualEntry 862)
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 100,fetchWidth (address l.actualEntry 100) 100,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
        jump_keeps h2 (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply jump_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.stream | exact act.freed
    · rw [if_neg lt,if_neg lt] at br
      rw [if_neg lt]
      let u3 := skipStep l.actualEntry 100 u2
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 100,fetchWidth (address l.actualEntry 100) 100,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
        skip_keeps h2 (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply skip_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.stream | exact act.freed
  · have p0 : At (a := a) l s 224 := act.atSite
    obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
      (inst224 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ act.sp 112 rfl (cell .linuxRV a.b 112) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv0 p1
    let u1 := regStep l.actualEntry 224 s 10 v
    change At (a := a) l u1 226 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 224,fetchWidth (address l.actualEntry 224) 224,
      [(.read,reg s .x2+112,8)]⟩] s u1 at r0
    rw [← e.located.entry,add] at r0
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
      (inst226 u1 (e.controls _ p1.frame).2.2) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 40 rfl
    let u2 := regStep l.actualEntry 226 u1 5 40
    change At (a := a) l u2 230 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 226,fetchWidth (address l.actualEntry 226) 226,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u1 10 v := word_set (validReg _ (by decide)) _
    have h2 : HasWord u2 10 v := h1.regKeep (by decide)
    have h3 : HasWord u2 5 40 := word_set (validReg _ (by decide)) _
    have br := one_bltu e p2 (lhs := 10) (rhs := 5) (target := 862) (by decide +kernel)
      (inst230 u2 (e.controls _ p2.frame).2.2)
      632 v 40 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h2 h3 rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    simp only [decide_eq_true_eq,show (40 : Address).toNat = 40 from rfl] at br
    simp only [show requiredSpace .data = 40 from rfl]
    by_cases lt : v.toNat < 40
    · rw [if_pos lt,if_pos lt] at br
      rw [if_pos lt]
      let u3 := jumpStep l.actualEntry 230 u2 (address l.actualEntry 862)
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 230,fetchWidth (address l.actualEntry 230) 230,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
        jump_keeps h2 (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply jump_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.stream | exact act.freed
    · rw [if_neg lt,if_neg lt] at br
      rw [if_neg lt]
      let u3 := skipStep l.actualEntry 230 u2
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 230,fetchWidth (address l.actualEntry 230) 230,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
        skip_keeps h2 (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply skip_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.stream | exact act.freed
  · have p0 : At (a := a) l s 460 := act.atSite
    obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
      (inst460 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ act.sp 112 rfl (cell .linuxRV a.b 112) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv0 p1
    let u1 := regStep l.actualEntry 460 s 10 v
    change At (a := a) l u1 462 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 460,fetchWidth (address l.actualEntry 460) 460,
      [(.read,reg s .x2+112,8)]⟩] s u1 at r0
    rw [← e.located.entry,add] at r0
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
      (inst462 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 24 rfl
    let u2 := regStep l.actualEntry 462 u1 5 24
    change At (a := a) l u2 464 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 462,fetchWidth (address l.actualEntry 462) 462,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u1 10 v := word_set (validReg _ (by decide)) _
    have h2 : HasWord u2 10 v := h1.regKeep (by decide)
    have h3 : HasWord u2 5 24 := word_set (validReg _ (by decide)) _
    have br := one_bltu e p2 (lhs := 10) (rhs := 5) (target := 862) (by decide +kernel)
      (inst464 u2 (e.controls _ p2.frame).2.2)
      398 v 24 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h2 h3 rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    simp only [decide_eq_true_eq,show (24 : Address).toNat = 24 from rfl] at br
    simp only [show requiredSpace .fin = 24 from rfl]
    by_cases lt : v.toNat < 24
    · rw [if_pos lt,if_pos lt] at br
      rw [if_pos lt]
      let u3 := jumpStep l.actualEntry 464 u2 (address l.actualEntry 862)
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 464,fetchWidth (address l.actualEntry 464) 464,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
        jump_keeps h2 (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply jump_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.stream | exact act.freed
    · rw [if_neg lt,if_neg lt] at br
      rw [if_neg lt]
      let u3 := skipStep l.actualEntry 464 u2
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 464,fetchWidth (address l.actualEntry 464) 464,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
        skip_keeps h2 (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply skip_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.stream | exact act.freed
  · have p0 : At (a := a) l s 548 := act.atSite
    obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
      (inst548 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ act.sp 112 rfl (cell .linuxRV a.b 112) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv0 p1
    let u1 := regStep l.actualEntry 548 s 10 v
    change At (a := a) l u1 550 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 548,fetchWidth (address l.actualEntry 548) 548,
      [(.read,reg s .x2+112,8)]⟩] s u1 at r0
    rw [← e.located.entry,add] at r0
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
      (inst550 u1 (e.controls _ p1.frame).2.2) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 32 rfl
    let u2 := regStep l.actualEntry 550 u1 5 32
    change At (a := a) l u2 554 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 550,fetchWidth (address l.actualEntry 550) 550,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u1 10 v := word_set (validReg _ (by decide)) _
    have h2 : HasWord u2 10 v := h1.regKeep (by decide)
    have h3 : HasWord u2 5 32 := word_set (validReg _ (by decide)) _
    have br := one_bltu e p2 (lhs := 10) (rhs := 5) (target := 862) (by decide +kernel)
      (inst554 u2 (e.controls _ p2.frame).2.2)
      308 v 32 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h2 h3 rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    simp only [decide_eq_true_eq,show (32 : Address).toNat = 32 from rfl] at br
    simp only [show requiredSpace .reset = 32 from rfl]
    by_cases lt : v.toNat < 32
    · rw [if_pos lt,if_pos lt] at br
      rw [if_pos lt]
      let u3 := jumpStep l.actualEntry 554 u2 (address l.actualEntry 862)
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 554,fetchWidth (address l.actualEntry 554) 554,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
        jump_keeps h2 (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply jump_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.stream | exact act.freed
    · rw [if_neg lt,if_neg lt] at br
      rw [if_neg lt]
      let u3 := skipStep l.actualEntry 554 u2
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 554,fetchWidth (address l.actualEntry 554) 554,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
        skip_keeps h2 (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply skip_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.stream | exact act.freed
  · have p0 : At (a := a) l s 648 := act.atSite
    obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
      (inst648 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ act.sp 112 rfl (cell .linuxRV a.b 112) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv0 p1
    let u1 := regStep l.actualEntry 648 s 10 v
    change At (a := a) l u1 650 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 648,fetchWidth (address l.actualEntry 648) 648,
      [(.read,reg s .x2+112,8)]⟩] s u1 at r0
    rw [← e.located.entry,add] at r0
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
      (inst650 u1 (e.controls _ p1.frame).2.2) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 32 rfl
    let u2 := regStep l.actualEntry 650 u1 5 32
    change At (a := a) l u2 654 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 650,fetchWidth (address l.actualEntry 650) 650,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u1 10 v := word_set (validReg _ (by decide)) _
    have h2 : HasWord u2 10 v := h1.regKeep (by decide)
    have h3 : HasWord u2 5 32 := word_set (validReg _ (by decide)) _
    have br := one_bltu e p2 (lhs := 10) (rhs := 5) (target := 862) (by decide +kernel)
      (inst654 u2 (e.controls _ p2.frame).2.2)
      208 v 32 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h2 h3 rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    simp only [decide_eq_true_eq,show (32 : Address).toNat = 32 from rfl] at br
    simp only [show requiredSpace .ack = 32 from rfl]
    by_cases lt : v.toNat < 32
    · rw [if_pos lt,if_pos lt] at br
      rw [if_pos lt]
      let u3 := jumpStep l.actualEntry 654 u2 (address l.actualEntry 862)
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 654,fetchWidth (address l.actualEntry 654) 654,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
        jump_keeps h2 (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply jump_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.stream | exact act.freed
    · rw [if_neg lt,if_neg lt] at br
      rw [if_neg lt]
      let u3 := skipStep l.actualEntry 654 u2
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 654,fetchWidth (address l.actualEntry 654) 654,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_,?_⟩,rfl,
        skip_keeps h2 (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply skip_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.stream | exact act.freed

end Quic.StreamTell.RISCV64
