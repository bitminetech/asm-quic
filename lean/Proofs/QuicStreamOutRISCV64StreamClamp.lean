import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Unsent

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

def loadStreamLimitLog (b : Buffers) : List Event :=
  [⟨address b.entry 784,fetchWidth (address b.entry 784) 784,[(.read,b.stream+120,8)]⟩,
   ⟨address b.entry 788,fetchWidth (address b.entry 788) 788,[]⟩,
   ⟨address b.entry 792,fetchWidth (address b.entry 792) 792,[]⟩]

theorem loadStreamLimitScope (e : Loaded l a) : Scoped .linuxRV a.b (loadStreamLimitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 784)
    (by change 784 + _ ≤ 1040;have := (fw 784).2;omega) (fw 784).1 (singleAccess
      (x := (.read,a.b.stream+120,8)) (show reads .linuxRV a.b (a.b.stream+120) 8 from
        .inl (g.streamRead (i := 120) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 788)
    (by change 788 + _ ≤ 1040;have := (fw 788).2;omega) (fw 788).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 792)
    (by change 792 + _ ≤ 1040;have := (fw 792).2;omega) (fw 792).1 noAccess) ?_
  exact .empty

def clampStreamLog (b : Buffers) (q : Quic.StreamOut.State) :=
  if q.sent ≤ b.q.txMax then loadStreamLimitLog b else loadStreamLimitLog b ++
    [⟨address b.entry 796,fetchWidth (address b.entry 796) 796,[]⟩]

theorem clampStreamScope (e : Loaded l a) (q : Quic.StreamOut.State) :
    Scoped .linuxRV a.b (clampStreamLog a.b q) := by
  have fw : 0 < fetchWidth (address a.b.entry 796) 796 ∧ fetchWidth (address a.b.entry 796) 796 ≤ 4 := by
    unfold fetchWidth;split <;> decide
  unfold clampStreamLog
  split
  · exact loadStreamLimitScope e
  · exact (loadStreamLimitScope e).append (.cons (e.geometry.observed (d := 796)
      (by change 796 + _ ≤ 1040;omega) fw.1 noAccess) .empty)

theorem clampStream (e : Loaded l a) (src : CreditAt l a s q 784 n)
    (data : LiveWords a.b q (fun v => mappedBytes (mapping a s) v 8)) :
    ∃ t, Path engine .linuxRV a.b (clampStreamLog a.b q) s t ∧ t.mem = s.mem ∧
      CreditAt l a t q 798 n ∧ HasNat t 29 (a.b.q.txMax - q.sent) := by
  have g := e.geometry
  have h0 := src.active
  have p0 := h0.atSite
  obtain ⟨sent,rs0,hs⟩ := src.sent
  obtain ⟨endAt,re0,he⟩ := src.last
  obtain ⟨count,rc0,hc⟩ := src.bytesLeft
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 28) (by decide +kernel)
    (inst784 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h0.stream 120 rfl
    (a.b.stream+120) rfl
    ⟨by decide,g.streamAligned (i := 120) (by decide) (by decide),.inl (g.streamRead (i := 120) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let cap := mappedBytes (mapping a s) (a.b.stream+120) 8
  have capNat : cap.toNat = a.b.q.txMax := data.tx
  let u1 := regStep l.actualEntry 784 s 28 cap
  change At (a := a) l u1 788 at p1
  have h1 : Active l a u1 788 q.wire.length := h0.regNext p1 (by decide)
  have arg1 : HasWord u1 28 cap := word_set (validReg _ (by decide)) _
  have ev0 := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 784,fetchWidth (address l.actualEntry 784) 784,
    [(.read,reg s .x18+120,8)]⟩] s u1 at ev0
  have loc0 : reg s .x18+120 = a.b.stream+120 := by
    have get : s.regs.get? .x18 = some a.b.stream := h0.stream
    simp [reg,get,BitVec.add_assoc]
  rw [loc0] at ev0
  have hi : HasWord u1 28 cap := arg1
  have lo : HasWord u1 6 sent := rs0.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_sub e p1 (lhs := 28) (rhs := 6) (dst := 29) (by decide +kernel)
    (inst788 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ hi lo rfl
  let u2 := regStep l.actualEntry 788 u1 29 (cap-sent)
  change At (a := a) l u2 792 at p2
  have h2 := h1.regNext p2 (by decide)
  have left : HasWord u2 28 cap := hi.regKeep (by decide)
  have right : HasWord u2 6 sent := lo.regKeep (by decide)
  have raw : HasWord u2 29 (cap-sent) := word_set (validReg _ (by decide)) _
  have rs : HasWord u2 6 sent := by
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact rs0
  have re : HasWord u2 7 endAt := by
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact re0
  have rc : HasWord u2 12 count := by
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact rc0
  have branch := one_branch e p2 (lhs := 28) (rhs := 6) (target := 798) (by decide +kernel)
    (inst792 u2 (e.controls _ p2.frame).2.2) .ge 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left right rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.ge.holds cap sent = decide (q.sent ≤ a.b.q.txMax) := by
    simp [Condition.holds,capNat,hs]
  rw [clampStreamLog,loadStreamLimitLog,e.located.entry]
  by_cases ok : q.sent ≤ a.b.q.txMax
  · simp only [test,decide_eq_true_eq,if_pos ok] at branch ⊢
    exact ⟨_,ev0.append (r1.path.append (branch.1.path)),rfl,
      ⟨h2.jumpNext branch.2,⟨_,jump_keeps rs (by decide) (by decide),hs⟩,
       ⟨_,jump_keeps re (by decide) (by decide),he⟩,⟨_,jump_keeps rc (by decide) (by decide),hc⟩⟩,
      ⟨_,jump_keeps raw (by decide) (by decide),wordSub capNat hs ok⟩⟩
  · simp only [test,decide_eq_true_eq,if_neg ok] at branch ⊢
    let v := skipStep l.actualEntry 792 u2
    have site : At (a := a) l v 796 := branch.2
    obtain ⟨zero,finish⟩ := one_addi e site (src := 0) (dst := 29) (by decide +kernel)
      (inst796 v (e.controls _ site.frame).2.1) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
    exact ⟨_,ev0.append (r1.path.append (branch.1.path.append (zero.path))),rfl,
      ⟨(h2.skipNext branch.2).regNext finish (by decide),
       ⟨sent,(skip_keeps rs (by decide) (by decide)).regKeep (by decide),hs⟩,
       ⟨endAt,(skip_keeps re (by decide) (by decide)).regKeep (by decide),he⟩,
       ⟨count,(skip_keeps rc (by decide) (by decide)).regKeep (by decide),hc⟩⟩,
      ⟨0,word_set (validReg _ (by decide)) _,(Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge ok))).symm⟩⟩

end Quic.StreamOut.RISCV64
