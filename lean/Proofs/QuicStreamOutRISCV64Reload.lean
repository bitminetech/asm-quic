import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64MarkFin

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

variable {n i : Nat}

structure Billing (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (i : Nat)
    (q : Quic.StreamOut.State) (job : Transfer) (n : Nat) : Prop where
  active : Active l a s i q.wire.length
  snapshot : ∃ m, Installed .linuxRV a.b m (bytes a s)
    ([(bodyStart .linuxRV+16,BitVec.ofNat 64 job.count),
      (bodyStart .linuxRV+8,finWord job.fin),(bodyStart .linuxRV+0,BitVec.ofNat 64 job.offset)] ++ dataSlots a) ∧
    DataView .linuxRV a.b (bytes a a.initial) m q
  actual : HasWord s 10 (BitVec.ofNat 64 n)
  flag : HasWord s 11 (finWord job.fin)
  count : HasWord s 12 (BitVec.ofNat 64 job.count)

theorem Billing.view (src : Billing l a s i q job n) : DataAt l a s i q := by
  obtain ⟨m,bank,data⟩ := src.snapshot
  exact ⟨src.active,m,bank.drop.drop.drop,data⟩

def reloadLog (b : Buffers) : List Event :=
  [⟨address b.entry 948,fetchWidth (address b.entry 948) 948,[(.read,localPtr .linuxRV b 8,8)]⟩,
   ⟨address b.entry 950,fetchWidth (address b.entry 950) 950,[(.read,localPtr .linuxRV b 16,8)]⟩]

theorem reloadScope (e : Loaded l a) : Scoped .linuxRV a.b (reloadLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 948)
    (by change 948 + _ ≤ 1040;have := (fw 948).2;omega) (fw 948).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 8,8)) (g.reportRead (d := 8) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 950)
    (by change 950 + _ ≤ 1040;have := (fw 950).2;omega) (fw 950).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 16,8)) (g.reportRead (d := 16) (by decide)))) ?_
  exact .empty

theorem reload (e : Loaded l a) (src : Returned l a q job .fresh ans s)
    (ok : reply ans = .sent) :
    ∃ t, Path engine .linuxRV a.b (reloadLog a.b) s t ∧
      Billing l a t 952 (afterFrame a.b q job ans) job ans.report.1 := by
  have h := src.active
  rw [responsePC,if_pos ok,rejoinPC] at h
  have bank := src.saved.drop.drop.drop.drop.drop
  have g := e.geometry
  have flag : wordAt (bytes a s) (localPtr .linuxRV a.b 8) = finWord job.fin :=
    bank.drop.value _ _ List.mem_cons_self
  have count : wordAt (bytes a s) (localPtr .linuxRV a.b 16) = BitVec.ofNat 64 job.count :=
    bank.value _ _ List.mem_cons_self
  have rd0 : canRead a.b (localPtr .linuxRV a.b 8) 8 :=
    ⟨by decide,g.localAlign (by decide) (by decide),g.reportRead (by decide)⟩
  have amt0 : mappedBytes (mapping a s) (localPtr .linuxRV a.b 8) 8 = finWord job.fin :=
    (mappedWord (g.reportValid (d := 8) (by decide)) rfl).trans flag
  obtain ⟨mv0,p1⟩ := one_load8 e h.atSite (src := 2) (dst := 11) (by decide +kernel)
    (inst948 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sp 120 rfl (localPtr .linuxRV a.b 8) rfl rd0
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [amt0] at mv0 p1
  let u := regStep l.actualEntry 948 s 11 (finWord job.fin)
  change At (a := a) l u 950 at p1
  have path0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 948,fetchWidth (address l.actualEntry 948) 948,
    [(.read,reg s .x2+120,8)]⟩] s u at path0
  rw [reg2 h.sp] at path0
  have h1 := h.regNext p1 (by decide)
  have rd1 : canRead a.b (localPtr .linuxRV a.b 16) 8 :=
    ⟨by decide,g.localAlign (by decide) (by decide),g.reportRead (by decide)⟩
  have amt1 : mappedBytes (mapping a u) (localPtr .linuxRV a.b 16) 8 = BitVec.ofNat 64 job.count :=
    (mappedWord (g.reportValid (d := 16) (by decide)) rfl).trans count
  obtain ⟨mv1,p2⟩ := one_load8 e h1.atSite (src := 2) (dst := 12) (by decide +kernel)
    (inst950 u (e.controls _ h1.atSite.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h1.sp 128 rfl (localPtr .linuxRV a.b 16) rfl rd1
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [amt1] at mv1 p2
  let v := regStep l.actualEntry 950 u 12 (BitVec.ofNat 64 job.count)
  change At (a := a) l v 952 at p2
  have path1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 950,fetchWidth (address l.actualEntry 950) 950,
    [(.read,reg u .x2+128,8)]⟩] u v at path1
  rw [reg2 h1.sp] at path1
  have h2 := h1.regNext p2 (by decide)
  rw [reloadLog,e.located.entry]
  refine ⟨v,path0.append path1,h2,⟨_,bank,src.data⟩,?_,?_,word_set (validReg _ (by decide)) _⟩
  · exact ((src.count ok).regKeep (by decide)).regKeep (by decide)
  · apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _

end Quic.StreamOut.RISCV64
