import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64StreamClamp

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

def loadConnLimitLog (b : Buffers) : List Event :=
  [⟨address b.entry 804,fetchWidth (address b.entry 804) 804,[]⟩,
   ⟨address b.entry 808,fetchWidth (address b.entry 808) 808,[(.read,b.connection+2112,8)]⟩,
   ⟨address b.entry 812,fetchWidth (address b.entry 812) 812,[]⟩,
   ⟨address b.entry 816,fetchWidth (address b.entry 816) 816,[(.read,b.connection+2120,8)]⟩,
   ⟨address b.entry 820,fetchWidth (address b.entry 820) 820,[]⟩,
   ⟨address b.entry 824,fetchWidth (address b.entry 824) 824,[]⟩]

theorem loadConnLimitScope (e : Loaded l a) : Scoped .linuxRV a.b (loadConnLimitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 804)
    (by change 804 + _ ≤ 1040;have := (fw 804).2;omega) (fw 804).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 808)
    (by change 808 + _ ≤ 1040;have := (fw 808).2;omega) (fw 808).1 (singleAccess
      (x := (.read,a.b.connection+2112,8)) (show reads .linuxRV a.b (a.b.connection+2112) 8 from
        .inl (g.connectionRead (i := 2112) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 812)
    (by change 812 + _ ≤ 1040;have := (fw 812).2;omega) (fw 812).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 816)
    (by change 816 + _ ≤ 1040;have := (fw 816).2;omega) (fw 816).1 (singleAccess
      (x := (.read,a.b.connection+2120,8)) (show reads .linuxRV a.b (a.b.connection+2120) 8 from
        .inl (g.connectionRead (i := 2120) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 820)
    (by change 820 + _ ≤ 1040;have := (fw 820).2;omega) (fw 820).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 824)
    (by change 824 + _ ≤ 1040;have := (fw 824).2;omega) (fw 824).1 noAccess) ?_
  exact .empty

def clampConnLog (b : Buffers) (q : Quic.StreamOut.State) :=
  if q.connSent ≤ b.q.connMax then loadConnLimitLog b else loadConnLimitLog b ++
    [⟨address b.entry 828,fetchWidth (address b.entry 828) 828,[]⟩]

theorem clampConnScope (e : Loaded l a) (q : Quic.StreamOut.State) :
    Scoped .linuxRV a.b (clampConnLog a.b q) := by
  have fw : 0 < fetchWidth (address a.b.entry 828) 828 ∧ fetchWidth (address a.b.entry 828) 828 ≤ 4 := by
    unfold fetchWidth;split <;> decide
  unfold clampConnLog
  split
  · exact loadConnLimitScope e
  · exact (loadConnLimitScope e).append (.cons (e.geometry.observed (d := 828)
      (by change 828 + _ ≤ 1040;omega) fw.1 noAccess) .empty)

theorem clampConn (e : Loaded l a) (src : CreditAt l a s q 804 n)
    (data : LiveWords a.b q (fun v => mappedBytes (mapping a s) v 8)) :
    ∃ t, Path engine .linuxRV a.b (clampConnLog a.b q) s t ∧ t.mem = s.mem ∧
      CreditAt l a t q 830 n ∧ HasNat t 29 (a.b.q.connMax - q.connSent) := by
  have g := e.geometry
  have h0 := src.active
  have p0 := h0.atSite
  obtain ⟨sent,rs0,hs⟩ := src.sent
  obtain ⟨endAt,re0,he⟩ := src.last
  obtain ⟨count,rc0,hc⟩ := src.bytesLeft
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst804 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h0.connection 2047 rfl
  let u1 := regStep l.actualEntry 804 s 31 (a.b.connection+2047)
  change At (a := a) l u1 808 at p1
  have h1 : Active l a u1 808 q.wire.length := h0.regNext p1 (by decide)
  have arg1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 31) (dst := 28) (by decide +kernel)
    (inst808 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ arg1 65 rfl
    (a.b.connection+2112) (by change a.b.connection+2047+65 = _;rw [BitVec.add_assoc];rfl)
    ⟨by decide,g.connAligned (i := 2112) (by decide) (by decide),.inl (g.connectionRead (i := 2112) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let cap := mappedBytes (mapping a u1) (a.b.connection+2112) 8
  have capNat : cap.toNat = a.b.q.connMax := data.limit
  let u2 := regStep l.actualEntry 808 u1 28 cap
  change At (a := a) l u2 812 at p2
  have h2 : Active l a u2 812 q.wire.length := h1.regNext p2 (by decide)
  have arg2 : HasWord u2 28 cap := word_set (validReg _ (by decide)) _
  have ev1 := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 808,fetchWidth (address l.actualEntry 808) 808,
    [(.read,reg u1 .x31+65,8)]⟩] u1 u2 at ev1
  have loc1 : reg u1 .x31+65 = a.b.connection+2112 := by
    have get : u1.regs.get? .x31 = some (a.b.connection+2047) := arg1
    simp [reg,get,BitVec.add_assoc]
  rw [loc1] at ev1
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 9) (dst := 31) (by decide +kernel)
    (inst812 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.connection 2047 rfl
  let u3 := regStep l.actualEntry 812 u2 31 (a.b.connection+2047)
  change At (a := a) l u3 816 at p3
  have h3 : Active l a u3 816 q.wire.length := h2.regNext p3 (by decide)
  have arg3 : HasWord u3 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  obtain ⟨r3,p4⟩ := one_load8 e p3 (src := 31) (dst := 30) (by decide +kernel)
    (inst816 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ arg3 73 rfl
    (a.b.connection+2120) (by change a.b.connection+2047+73 = _;rw [BitVec.add_assoc];rfl)
    ⟨by decide,g.connAligned (i := 2120) (by decide) (by decide),.inl (g.connectionRead (i := 2120) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let spent := mappedBytes (mapping a u3) (a.b.connection+2120) 8
  have spentNat : spent.toNat = q.connSent := data.charged
  let u4 := regStep l.actualEntry 816 u3 30 spent
  change At (a := a) l u4 820 at p4
  have h4 : Active l a u4 820 q.wire.length := h3.regNext p4 (by decide)
  have arg4 : HasWord u4 30 spent := word_set (validReg _ (by decide)) _
  have ev3 := r3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 816,fetchWidth (address l.actualEntry 816) 816,
    [(.read,reg u3 .x31+73,8)]⟩] u3 u4 at ev3
  have loc3 : reg u3 .x31+73 = a.b.connection+2120 := by
    have get : u3.regs.get? .x31 = some (a.b.connection+2047) := arg3
    simp [reg,get,BitVec.add_assoc]
  rw [loc3] at ev3
  have hi : HasWord u4 28 cap := by
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact arg2
  have lo : HasWord u4 30 spent := arg4
  obtain ⟨r4,p5⟩ := one_sub e p4 (lhs := 28) (rhs := 30) (dst := 29) (by decide +kernel)
    (inst820 u4 (e.controls _ p4.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ hi lo rfl
  let u5 := regStep l.actualEntry 820 u4 29 (cap-spent)
  change At (a := a) l u5 824 at p5
  have h5 := h4.regNext p5 (by decide)
  have left : HasWord u5 28 cap := hi.regKeep (by decide)
  have right : HasWord u5 30 spent := lo.regKeep (by decide)
  have raw : HasWord u5 29 (cap-spent) := word_set (validReg _ (by decide)) _
  have rs : HasWord u5 6 sent := by
    iterate 5 apply HasWord.regKeep _ (by decide)
    exact rs0
  have re : HasWord u5 7 endAt := by
    iterate 5 apply HasWord.regKeep _ (by decide)
    exact re0
  have rc : HasWord u5 12 count := by
    iterate 5 apply HasWord.regKeep _ (by decide)
    exact rc0
  have branch := one_branch e p5 (lhs := 28) (rhs := 30) (target := 830) (by decide +kernel)
    (inst824 u5 (e.controls _ p5.frame).2.2) .ge 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left right rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.ge.holds cap spent = decide (q.connSent ≤ a.b.q.connMax) := by
    simp [Condition.holds,capNat,spentNat]
  rw [clampConnLog,loadConnLimitLog,e.located.entry]
  by_cases ok : q.connSent ≤ a.b.q.connMax
  · simp only [test,decide_eq_true_eq,if_pos ok] at branch ⊢
    exact ⟨_,r0.path.append (ev1.append (r2.path.append (ev3.append (r4.path.append (branch.1.path))))),rfl,
      ⟨h5.jumpNext branch.2,⟨_,jump_keeps rs (by decide) (by decide),hs⟩,
       ⟨_,jump_keeps re (by decide) (by decide),he⟩,⟨_,jump_keeps rc (by decide) (by decide),hc⟩⟩,
      ⟨_,jump_keeps raw (by decide) (by decide),wordSub capNat spentNat ok⟩⟩
  · simp only [test,decide_eq_true_eq,if_neg ok] at branch ⊢
    let v := skipStep l.actualEntry 824 u5
    have site : At (a := a) l v 828 := branch.2
    obtain ⟨zero,finish⟩ := one_addi e site (src := 0) (dst := 29) (by decide +kernel)
      (inst828 v (e.controls _ site.frame).2.1) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
    exact ⟨_,r0.path.append (ev1.append (r2.path.append (ev3.append (r4.path.append (branch.1.path.append (zero.path)))))),rfl,
      ⟨(h5.skipNext branch.2).regNext finish (by decide),
       ⟨sent,(skip_keeps rs (by decide) (by decide)).regKeep (by decide),hs⟩,
       ⟨endAt,(skip_keeps re (by decide) (by decide)).regKeep (by decide),he⟩,
       ⟨count,(skip_keeps rc (by decide) (by decide)).regKeep (by decide),hc⟩⟩,
      ⟨0,word_set (validReg _ (by decide)) _,(Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge ok))).symm⟩⟩

end Quic.StreamOut.RISCV64
