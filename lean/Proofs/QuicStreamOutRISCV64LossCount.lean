import Proofs.QuicStreamOutHeadLoss
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64LostSites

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

def lossCountLog (b : Buffers) : List Event :=
  [⟨address b.entry 654,fetchWidth (address b.entry 654) 654,[(.read,b.stream+128,8)]⟩,
   ⟨address b.entry 658,fetchWidth (address b.entry 658) 658,[]⟩,
   ⟨address b.entry 662,fetchWidth (address b.entry 662) 662,[]⟩]

theorem lossCountScope (e : Loaded l a) : Scoped .linuxRV a.b (lossCountLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 654)
    (by change 654 + _ ≤ 1040;have := (fw 654).2;omega) (fw 654).1 (singleAccess
      (x := (.read,a.b.stream+128,8)) (show reads .linuxRV a.b (a.b.stream+128) 8 from
        .inl (g.streamRead (i := 128) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 658)
    (by change 658 + _ ≤ 1040;have := (fw 658).2;omega) (fw 658).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 662)
    (by change 662 + _ ≤ 1040;have := (fw 662).2;omega) (fw 662).1 noAccess) ?_
  exact .empty

theorem lossCount (e : Loaded l a) (h : Active l a s 654 n) {flags : Address}
    (data : mappedBytes (mapping a s) (a.b.stream+128) 8 = flags) :
    ∃ t, Path engine .linuxRV a.b (lossCountLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 255 = 0 then 726 else 666) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.stream+128) 8 :=
    ⟨by decide,e.geometry.streamAligned (i := 128) (by decide) (by decide),.inl (e.geometry.streamRead (i := 128) (by decide))⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst654 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.stream 128 rfl (a.b.stream+128) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 654 s 5 (flags)
  change At (a := a) l u1 658 at p1
  have a1 : Active l a u1 658 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst658 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 255 rfl
  let u2 := regStep l.actualEntry 658 u1 5 (flags &&& 255)
  change At (a := a) l u2 662 at p2
  have a2 : Active l a u2 662 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 255) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 726) (by decide +kernel)
    (inst662 u2 (e.controls _ p2.frame).2.2) .eq 64 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 654,fetchWidth (address l.actualEntry 654) 654,[(.read,a.b.stream+128,8)]⟩,
       ⟨address l.actualEntry 658,fetchWidth (address l.actualEntry 658) 658,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 654,fetchWidth (address l.actualEntry 654) 654,
      [(.read,reg s .x18+128,8)]⟩] s u1 at first
    have base : reg s .x18 = a.b.stream := by
      have start : s.regs.get? .x18 = some a.b.stream := h.stream
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.eq.holds (flags &&& 255) 0 =
      decide (flags &&& 255 = 0) := by rfl
  simp only [test] at branch
  rw [lossCountLog,e.located.entry]
  by_cases take : flags &&& 255 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

theorem testLoss (e : Loaded l a) (src : DataAt l a s 654 q) :
    ∃ t, Path engine .linuxRV a.b (lossCountLog a.b) s t ∧
      DataAt l a t (if q.losses.count = 0 then 726 else 666) q := by
  obtain ⟨t,path,mem,next⟩ := lossCount e src.1 rfl
  have zero := maskedCount (src.words e).losses.count
  simp only [zero] at next
  exact ⟨t,path,src.step next mem⟩

end Quic.StreamOut.RISCV64
