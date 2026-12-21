import Proofs.QuicConnTellRISCV64QueryRoom
import Proofs.QuicConnTellRISCV64Compare

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnTell.Registered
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

variable {q : Request} {state : Quic.ConnTell.Cursor} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

def roomResumePC : NoticeSite → Nat
  | .opened => 78
  | .failed => 360
  | .closed => 418

def roomComparePC : NoticeSite → Nat
  | .opened => 80
  | .failed => 362
  | .closed => 420

def roomBranchPC : NoticeSite → Nat
  | .opened => 84
  | .failed => 366
  | .closed => 424

def roomFitsPC : NoticeSite → Nat
  | .opened => 88
  | .failed => 370
  | .closed => 428

def requiredSpace : NoticeSite → Nat
  | .opened => 216
  | .failed => 48
  | .closed => 48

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
      change _ ≤ 536
      have := (fw (roomResumePC j)).2
      have : roomResumePC j ≤ 424 := by cases j <;> decide
      omega) (fw (roomResumePC j)).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 112,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 112) 8 from
        .inr (.inr (.inr (.inr (g.frameRead (d := 112) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := roomComparePC j)
    (by
      change _ ≤ 536
      have := (fw (roomComparePC j)).2
      have : roomComparePC j ≤ 424 := by cases j <;> decide
      omega) (fw (roomComparePC j)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := roomBranchPC j)
    (by
      change _ ≤ 536
      have := (fw (roomBranchPC j)).2
      have : roomBranchPC j ≤ 424 := by cases j <;> decide
      omega) (fw (roomBranchPC j)).1 noAccess) ?_
  exact .empty

theorem fitPath {v : Address} (e : Loaded l a)
    (act : Active l a s (callOffset j.roomCall + 4))
    (cellValue : wordAt (bytes a s) (cell .linuxRV a.b (sharedOffset .linuxRV)) = v) :
    ∃ t, Path engine .linuxRV a.b (fitLog a.b j) s t ∧
      Active l a t (if v.toNat < requiredSpace j then 504 else roomFitsPC j) ∧
      bytes a t = bytes a s ∧ HasWord t 10 v ∧
      (∀ v, HasWord s 19 v → HasWord t 19 v) ∧ (∀ v, HasWord s 20 v → HasWord t 20 v) := by
  have g := e.geometry
  have slot : wordAt (bytes a s) (cell .linuxRV a.b 112) = v := by
    exact cellValue
  have rd : canRead a.b (cell .linuxRV a.b 112) 8 :=
    ⟨by decide,g.cellAligned (d := 112) (by decide) (by decide),
      .inr (.inr (.inr (.inr (g.frameRead (d := 112) (by decide) (by decide)))))⟩
  have value : mappedBytes (mapping a s) (cell .linuxRV a.b 112) 8 = v :=
    (mappedWord (g.frameFit (d := 112) (by decide)) rfl).trans slot
  have add : reg s .x2 + 112 = cell .linuxRV a.b 112 := by
    have sp : s.regs.get? .x2 = some (a.b.fp .linuxRV) := act.sp
    simp [reg,sp,cell]
  cases j
  · have p0 : At (a := a) l s 78 := act.atSite
    obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
      (inst78 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ act.sp 112 rfl (cell .linuxRV a.b 112) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv0 p1
    let u1 := regStep l.actualEntry 78 s 10 v
    change At (a := a) l u1 80 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 78,fetchWidth (address l.actualEntry 78) 78,
      [(.read,reg s .x2+112,8)]⟩] s u1 at r0
    rw [← e.located.entry,add] at r0
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
      (inst80 u1 (e.controls _ p1.frame).2.2) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 216 rfl
    let u2 := regStep l.actualEntry 80 u1 5 216
    change At (a := a) l u2 84 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 80,fetchWidth (address l.actualEntry 80) 80,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u1 10 v := word_set (validReg _ (by decide)) _
    have h2 : HasWord u2 10 v := h1.regKeep (by decide)
    have h3 : HasWord u2 5 216 := word_set (validReg _ (by decide)) _
    have br := one_bltu e p2 (lhs := 10) (rhs := 5) (target := 504) (by decide +kernel)
      (inst84 u2 (e.controls _ p2.frame).2.2)
      420 v 216 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h2 h3 rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    simp only [decide_eq_true_eq,show (216 : Address).toNat = 216 from rfl] at br
    simp only [show requiredSpace .opened = 216 from rfl]
    by_cases lt : v.toNat < 216
    · rw [if_pos lt,if_pos lt] at br
      rw [if_pos lt]
      let u3 := jumpStep l.actualEntry 84 u2 (address l.actualEntry 504)
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 84,fetchWidth (address l.actualEntry 84) 84,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_⟩,rfl,
        jump_keeps h2 (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply jump_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.reserve
    · rw [if_neg lt,if_neg lt] at br
      rw [if_neg lt]
      let u3 := skipStep l.actualEntry 84 u2
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 84,fetchWidth (address l.actualEntry 84) 84,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_⟩,rfl,
        skip_keeps h2 (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply skip_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.reserve
  · have p0 : At (a := a) l s 360 := act.atSite
    obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
      (inst360 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ act.sp 112 rfl (cell .linuxRV a.b 112) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv0 p1
    let u1 := regStep l.actualEntry 360 s 10 v
    change At (a := a) l u1 362 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 360,fetchWidth (address l.actualEntry 360) 360,
      [(.read,reg s .x2+112,8)]⟩] s u1 at r0
    rw [← e.located.entry,add] at r0
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
      (inst362 u1 (e.controls _ p1.frame).2.2) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 48 rfl
    let u2 := regStep l.actualEntry 362 u1 5 48
    change At (a := a) l u2 366 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 362,fetchWidth (address l.actualEntry 362) 362,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u1 10 v := word_set (validReg _ (by decide)) _
    have h2 : HasWord u2 10 v := h1.regKeep (by decide)
    have h3 : HasWord u2 5 48 := word_set (validReg _ (by decide)) _
    have br := one_bltu e p2 (lhs := 10) (rhs := 5) (target := 504) (by decide +kernel)
      (inst366 u2 (e.controls _ p2.frame).2.2)
      138 v 48 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h2 h3 rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    simp only [decide_eq_true_eq,show (48 : Address).toNat = 48 from rfl] at br
    simp only [show requiredSpace .failed = 48 from rfl]
    by_cases lt : v.toNat < 48
    · rw [if_pos lt,if_pos lt] at br
      rw [if_pos lt]
      let u3 := jumpStep l.actualEntry 366 u2 (address l.actualEntry 504)
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 366,fetchWidth (address l.actualEntry 366) 366,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_⟩,rfl,
        jump_keeps h2 (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply jump_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.reserve
    · rw [if_neg lt,if_neg lt] at br
      rw [if_neg lt]
      let u3 := skipStep l.actualEntry 366 u2
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 366,fetchWidth (address l.actualEntry 366) 366,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_⟩,rfl,
        skip_keeps h2 (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply skip_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.reserve
  · have p0 : At (a := a) l s 418 := act.atSite
    obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
      (inst418 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ act.sp 112 rfl (cell .linuxRV a.b 112) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv0 p1
    let u1 := regStep l.actualEntry 418 s 10 v
    change At (a := a) l u1 420 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 418,fetchWidth (address l.actualEntry 418) 418,
      [(.read,reg s .x2+112,8)]⟩] s u1 at r0
    rw [← e.located.entry,add] at r0
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
      (inst420 u1 (e.controls _ p1.frame).2.2) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 48 rfl
    let u2 := regStep l.actualEntry 420 u1 5 48
    change At (a := a) l u2 424 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 420,fetchWidth (address l.actualEntry 420) 420,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u1 10 v := word_set (validReg _ (by decide)) _
    have h2 : HasWord u2 10 v := h1.regKeep (by decide)
    have h3 : HasWord u2 5 48 := word_set (validReg _ (by decide)) _
    have br := one_bltu e p2 (lhs := 10) (rhs := 5) (target := 504) (by decide +kernel)
      (inst424 u2 (e.controls _ p2.frame).2.2)
      80 v 48 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h2 h3 rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    simp only [decide_eq_true_eq,show (48 : Address).toNat = 48 from rfl] at br
    simp only [show requiredSpace .closed = 48 from rfl]
    by_cases lt : v.toNat < 48
    · rw [if_pos lt,if_pos lt] at br
      rw [if_pos lt]
      let u3 := jumpStep l.actualEntry 424 u2 (address l.actualEntry 504)
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 424,fetchWidth (address l.actualEntry 424) 424,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_⟩,rfl,
        jump_keeps h2 (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => jump_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply jump_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.reserve
    · rw [if_neg lt,if_neg lt] at br
      rw [if_neg lt]
      let u3 := skipStep l.actualEntry 424 u2
      have r2 := br.1.path
      change Path engine .linuxRV a.b [⟨address l.actualEntry 424,fetchWidth (address l.actualEntry 424) 424,[]⟩] u2 u3 at r2
      rw [← e.located.entry] at r2
      refine ⟨u3,r0.append (r1.append r2),⟨br.2,?_,?_,?_,?_,?_⟩,rfl,
        skip_keeps h2 (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide),
        fun _ h => skip_keeps ((h.regKeep (dst := 10) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
      all_goals
        apply skip_keeps _ (by decide) (by decide)
        iterate 2 (apply HasWord.regKeep _ (by decide))
        first | exact act.sp | exact act.arena | exact act.actions | exact act.connection |
          exact act.reserve

end Quic.ConnTell.RISCV64
