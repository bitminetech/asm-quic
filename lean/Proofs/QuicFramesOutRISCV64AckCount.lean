import Proofs.QuicFramesOutRISCV64AckFlags
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutWord

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

theorem Opened.ackData {i : Nat} (e : Loaded l a) (h : Opened l a s i) :
    AckFields a.b (fun v => mappedBytes (mapping a s) v 8) :=
  h.2.ackFields e.geometry e.fields (fun v fit => mappedWord fit rfl) (fun v fit => mappedWord fit rfl)

def loadCountLog (b : Buffers) : List Event :=
  [⟨address b.entry 78,fetchWidth (address b.entry 78) 78,[(.read,b.sprec+40,8)]⟩]

theorem loadCountScope (e : Loaded l a) : Scoped .linuxRV a.b (loadCountLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 78)
    (by change 78 + _ ≤ 1012;have := (fw 78).2;omega) (fw 78).1 (singleAccess
      (x := (.read,a.b.sprec+40,8)) (show reads .linuxRV a.b (a.b.sprec+40) 8 from .inl (g.spaceRead (i := 40) (by decide))))) ?_
  exact .empty

theorem loadCount (e : Loaded l a) (h : Opened l a s 78) :
    ∃ t, Path engine .linuxRV a.b (loadCountLog a.b) s t ∧
      Opened l a t 82 ∧ CountReg t a.b.ackCount.toBitVec := by
  have g := e.geometry
  have value := (h.ackData e).count
  have act := h.1
  have ok : canRead a.b (a.b.sprec+40) 8 :=
    ⟨by decide,g.spaceAligned (i := 40) (by decide) (by decide),.inl (g.spaceRead (i := 40) (by decide))⟩
  obtain ⟨r,p⟩ := one_load8 e act.atSite (src := 24) (dst := 5) (by decide +kernel)
    (inst78 s (e.controls _ act.atSite.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.sprec 40 rfl (a.b.sprec+40) rfl ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  change mappedBytes (mapping a s) (a.b.sprec+40) 8 = _ at value
  rw [value] at r p
  let t := regStep l.actualEntry 78 s 5 a.b.ackCount.toBitVec
  change At (a := a) l t 82 at p
  have path := r.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 78,fetchWidth (address l.actualEntry 78) 78,
    [(.read,reg s .x24+40,8)]⟩] s t at path
  have eq : reg s .x24 = a.b.sprec := by
    have q : s.regs.get? .x24 = some a.b.sprec := act.sprec
    simp [reg,q]
  rw [eq,← e.located.entry] at path
  exact ⟨t,path,⟨act.regNext p (by decide),h.2⟩,word_set (validReg _ (by decide)) _⟩

def countTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 94,fetchWidth (address b.entry 94) 94,[]⟩]

theorem countTestScope (e : Loaded l a) : Scoped .linuxRV a.b (countTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 94)
    (by change 94 + _ ≤ 1012;have := (fw 94).2;omega) (fw 94).1 noAccess) ?_
  exact .empty

theorem countTest (e : Loaded l a) (h : Active l a s 94 n)
    (value : CountReg s a.b.ackCount.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (countTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.ackCount = 0 then 474 else 98) n := by
  have eq : a.b.ackCount.toBitVec = 0 ↔ a.b.ackCount = 0 :=
    ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  unfold CountReg at value
  have run := one_branch e h.atSite (lhs := 5) (rhs := 0) (target := 474) (by decide +kernel)
    (inst94 s (e.controls _ h.atSite.frame).2.2) .eq 380 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Condition.holds,eq] at run
  rw [countTestLog,e.located.entry]
  by_cases z : a.b.ackCount = 0
  · simp only [decide_eq_true_eq,if_pos z] at run ⊢
    exact ⟨_,run.1.path,rfl,h.jumpNext run.2⟩
  · simp only [decide_eq_true_eq,if_neg z] at run ⊢
    exact ⟨_,run.1.path,rfl,h.skipNext run.2⟩

end Quic.FramesOut.RISCV64
