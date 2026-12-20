import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64NewSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {n : Nat}

def finRequestedLog (b : Buffers) : List Event :=
  [⟨address b.entry 836,fetchWidth (address b.entry 836) 836,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 840,fetchWidth (address b.entry 840) 840,[]⟩,
   ⟨address b.entry 842,fetchWidth (address b.entry 842) 842,[]⟩,
   ⟨address b.entry 846,fetchWidth (address b.entry 846) 846,[]⟩]

theorem finRequestedScope (e : Loaded l a) : Scoped .linuxRV a.b (finRequestedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 836)
    (by change 836 + _ ≤ 1040;have := (fw 836).2;omega) (fw 836).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from
        .inl (g.streamRead (i := 48) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 840)
    (by change 840 + _ ≤ 1040;have := (fw 840).2;omega) (fw 840).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 842)
    (by change 842 + _ ≤ 1040;have := (fw 842).2;omega) (fw 842).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 846)
    (by change 846 + _ ≤ 1040;have := (fw 846).2;omega) (fw 846).1 noAccess) ?_
  exact .empty


theorem finRequested (e : Loaded l a) (src : CreditAt l a s q 836 n)
    (flags : guardWord a.b s a = q.flags.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (finRequestedLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt l a t q (if q.flags.toBitVec &&& 16 = 0 then 870 else 850) n ∧
      HasWord t 5 q.flags.toBitVec ∧ HasWord t 11 0 := by
  have h := src.active
  obtain ⟨sent,rs,hs⟩ := src.sent
  obtain ⟨endAt,re,he⟩ := src.last
  obtain ⟨count,rc,hc⟩ := src.bytesLeft
  have p0 := h.atSite
  have h0 := h
  have ok : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,e.geometry.flagRange.2,.inl e.geometry.flagRange.1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst836 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.stream 48 rfl (a.b.stream+48) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at flags
  rw [flags] at r0 p1
  let u1 := regStep l.actualEntry 836 s 5 q.flags.toBitVec
  change At (a := a) l u1 840 at p1
  have h1 := h.regNext p1 (by decide)
  have flags1 : HasWord u1 5 q.flags.toBitVec := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 11) (by decide +kernel)
    (inst840 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u2 := regStep l.actualEntry 840 u1 11 0
  change At (a := a) l u2 842 at p2
  have h2 := h1.regNext p2 (by decide)
  have flags2 : HasWord u2 5 q.flags.toBitVec := flags1.regKeep (by decide)
  have zero : HasWord u2 11 0 := word_set (validReg _ (by decide)) _
  have first := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 836,fetchWidth (address l.actualEntry 836) 836,
    [(.read,reg s .x18+48,8)]⟩] s u1 at first
  have base : reg s .x18 = a.b.stream := by
    have eq : s.regs.get? .x18 = some a.b.stream := h.stream
    simp [reg,eq]
  rw [base] at first
  obtain ⟨r2,p3⟩ := one_andi e p2 (src := 5) (dst := 28) (by decide +kernel)
    (inst842 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flags2 16 rfl
  let u3 := regStep l.actualEntry 842 u2 28 (q.flags.toBitVec &&& 16)
  change At (a := a) l u3 846 at p3
  have active := h2.regNext p3 (by decide)
  have val : HasWord u3 28 (q.flags.toBitVec &&& 16) := word_set (validReg _ (by decide)) _
  have flag : HasWord u3 5 q.flags.toBitVec := flags2.regKeep (by decide)
  have out : HasWord u3 11 0 := zero.regKeep (by decide)
  have rs1 : HasWord u3 6 sent := by
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact rs
  have re1 : HasWord u3 7 endAt := by
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact re
  have rc1 : HasWord u3 12 count := by
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact rc
  have branch := one_branch e p3 (lhs := 28) (rhs := 0) (target := 870) (by decide +kernel)
    (inst846 u3 (e.controls _ p3.frame).2.2) .eq 24 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have eq : Condition.eq.holds (q.flags.toBitVec &&& 16) 0 = decide (q.flags.toBitVec &&& 16 = 0) := rfl
  rw [finRequestedLog,e.located.entry]
  by_cases take : q.flags.toBitVec &&& 16 = 0
  · simp only [eq,decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,first.append (r1.path.append (r2.path.append branch.1.path)),rfl,
      ⟨active.jumpNext branch.2,
        ⟨sent,jump_keeps rs1 (by decide) (by decide),hs⟩,
        ⟨endAt,jump_keeps re1 (by decide) (by decide),he⟩,
        ⟨count,jump_keeps rc1 (by decide) (by decide),hc⟩⟩,
      jump_keeps flag (by decide) (by decide),jump_keeps out (by decide) (by decide)⟩
  · simp only [eq,decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,first.append (r1.path.append (r2.path.append branch.1.path)),rfl,
      ⟨active.skipNext branch.2,
        ⟨sent,skip_keeps rs1 (by decide) (by decide),hs⟩,
        ⟨endAt,skip_keeps re1 (by decide) (by decide),he⟩,
        ⟨count,skip_keeps rc1 (by decide) (by decide),hc⟩⟩,
      skip_keeps flag (by decide) (by decide),skip_keeps out (by decide) (by decide)⟩

def alreadySentLog (b : Buffers) : List Event :=
  [⟨address b.entry 850,fetchWidth (address b.entry 850) 850,[]⟩,
   ⟨address b.entry 854,fetchWidth (address b.entry 854) 854,[]⟩]

theorem alreadySentScope (e : Loaded l a) : Scoped .linuxRV a.b (alreadySentLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 850)
    (by change 850 + _ ≤ 1040;have := (fw 850).2;omega) (fw 850).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 854)
    (by change 854 + _ ≤ 1040;have := (fw 854).2;omega) (fw 854).1 noAccess) ?_
  exact .empty


theorem alreadySent (e : Loaded l a) (src : CreditAt l a s q 850 n)
    (flags : HasWord s 5 q.flags.toBitVec) (zero : HasWord s 11 0) :
    ∃ t, Path engine .linuxRV a.b (alreadySentLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt l a t q (if q.flags.toBitVec &&& 32 ≠ 0 then 870 else 858) n ∧
      HasWord t 5 q.flags.toBitVec ∧ HasWord t 11 0 := by
  have h := src.active
  obtain ⟨sent,rs,hs⟩ := src.sent
  obtain ⟨endAt,re,he⟩ := src.last
  obtain ⟨count,rc,hc⟩ := src.bytesLeft
  have p0 := h.atSite
  have h0 := h
  obtain ⟨r0,p1⟩ := one_andi e p0 (src := 5) (dst := 28) (by decide +kernel)
    (inst850 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flags 32 rfl
  let u1 := regStep l.actualEntry 850 s 28 (q.flags.toBitVec &&& 32)
  change At (a := a) l u1 854 at p1
  have active := h0.regNext p1 (by decide)
  have val : HasWord u1 28 (q.flags.toBitVec &&& 32) := word_set (validReg _ (by decide)) _
  have flag : HasWord u1 5 q.flags.toBitVec := flags.regKeep (by decide)
  have out : HasWord u1 11 0 := zero.regKeep (by decide)
  have rs1 : HasWord u1 6 sent := by
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact rs
  have re1 : HasWord u1 7 endAt := by
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact re
  have rc1 : HasWord u1 12 count := by
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact rc
  have branch := one_branch e p1 (lhs := 28) (rhs := 0) (target := 870) (by decide +kernel)
    (inst854 u1 (e.controls _ p1.frame).2.2) .ne 16 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have eq : Condition.ne.holds (q.flags.toBitVec &&& 32) 0 = decide (q.flags.toBitVec &&& 32 ≠ 0) := rfl
  rw [alreadySentLog,e.located.entry]
  by_cases take : q.flags.toBitVec &&& 32 ≠ 0
  · simp only [eq,decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,r0.path.append branch.1.path,rfl,
      ⟨active.jumpNext branch.2,
        ⟨sent,jump_keeps rs1 (by decide) (by decide),hs⟩,
        ⟨endAt,jump_keeps re1 (by decide) (by decide),he⟩,
        ⟨count,jump_keeps rc1 (by decide) (by decide),hc⟩⟩,
      jump_keeps flag (by decide) (by decide),jump_keeps out (by decide) (by decide)⟩
  · simp only [eq,decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,r0.path.append branch.1.path,rfl,
      ⟨active.skipNext branch.2,
        ⟨sent,skip_keeps rs1 (by decide) (by decide),hs⟩,
        ⟨endAt,skip_keeps re1 (by decide) (by decide),he⟩,
        ⟨count,skip_keeps rc1 (by decide) (by decide),hc⟩⟩,
      skip_keeps flag (by decide) (by decide),skip_keeps out (by decide) (by decide)⟩

end Quic.StreamOut.RISCV64
