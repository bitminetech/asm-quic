import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64TestFresh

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

def selectFreshLog (b : Buffers) : List Event :=
  [⟨address b.entry 874,fetchWidth (address b.entry 874) 874,[]⟩,
   ⟨address b.entry 876,fetchWidth (address b.entry 876) 876,[]⟩]

theorem selectFreshScope (e : Loaded l a) : Scoped .linuxRV a.b (selectFreshLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 874)
    (by change 874 + _ ≤ 1040;have := (fw 874).2;omega) (fw 874).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 876)
    (by change 876 + _ ≤ 1040;have := (fw 876).2;omega) (fw 876).1 noAccess) ?_
  exact .empty

theorem selectFresh (e : Loaded l a) (src : DataAt l a s 874 q)
    (credit : CreditAt l a s q 874 (allowance a.b.q q))
    (flag : HasWord s 11 (finWord (wantFin a.b.q q))) :
    ∃ t m, Path engine .linuxRV a.b (selectFreshLog a.b) s t ∧
      Selected l a m q (freshJob a.b q) .fresh t ∧
      DataView .linuxRV a.b (bytes a a.initial) m q := by
  obtain ⟨h,m,bank,data⟩ := src
  obtain ⟨x,hx,sent⟩ := credit.sent
  obtain ⟨y,hy,count⟩ := credit.bytesLeft
  rw [wordFromNat sent] at hx
  rw [wordFromNat count] at hy
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 6) (dst := 10) (by decide +kernel)
    (inst874 s (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl hx rfl
  rw [show (0 : Address) + BitVec.ofNat 64 q.sent = BitVec.ofNat 64 q.sent by simp] at r0 p1
  let u := regStep l.actualEntry 874 s 10 (BitVec.ofNat 64 q.sent)
  change At (a := a) l u 876 at p1
  have h1 := h.regNext p1 (by decide)
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 22) (by decide +kernel)
    (inst876 u (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  rw [selectFreshLog,e.located.entry]
  refine ⟨_,m,r0.path.append r1.path,⟨h1.tagNext p2,bank,?_,?_,?_,?_⟩,data⟩
  · apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  · exact (flag.regKeep (by decide)).regKeep (by decide)
  · exact (hy.regKeep (by decide)).regKeep (by decide)
  · exact word_set (validReg _ (by decide)) _

end Quic.StreamOut.RISCV64
