import Proofs.QuicOnLossTimerX86KeyRead
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {v : Address}

theorem byteTest2 (v : Address) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .b ((Value.trunc .b v) &&& 2#64) u f) =
      decide (v &&& 2#64 = 0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,BitVec.and_assoc]

def hasHandshakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 371, 3, []⟩,
   ⟨p.entry + 374, 2, []⟩]

theorem hasHandshakeScope (e : Loaded load a) :
    Scoped os.profile a.b (hasHandshakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 371) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 374) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hasHandshake (e : Loaded load a) (h : KeyState a 371 v s) :
    ∃ z, Runs a (hasHandshakeLog a.b) s z ∧
      KeyState a (if v &&& 2#64 = 0#64 then 387 else 376) v z := by
  have c := h.sel.ready
  have p := c.here
  let u95 := opf6c102 s
  have r94 := site94 e p
  have p95 : At a u95 374 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r94
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.e.eval u95.flags = decide (v &&& 2#64 = 0#64) := by
    change Cc.e.eval (Flags.logic .b ((Value.trunc .b s.regs.rcx) &&& 2#64)
      s.undefBit.1 s.flags) = _
    rw [byteTest2,h.value]
  have r := site95 e p95
  let dest := a.b.entry + BitVec.ofNat 64 (if v &&& 2#64 = 0#64 then 387 else 376)
  let z := {u95 with rip := dest}
  have jump : op740b u95 = z := by
    unfold op740b z dest
    rw [cond,p95.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 374#64 + 2 + 11 = a.b.entry + BitVec.ofNat 64 387 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 387 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p95.pc] at r
  exact ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,h.sel.value⟩,h.value⟩

theorem byteTest4 (v : Address) (u : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .b ((Value.trunc .b v) &&& 4#64) u f) =
      decide (v &&& 4#64 ≠ 0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,BitVec.and_assoc]

def keysDiscardedLog (p : Buffers) : List Event :=
  [⟨p.entry + 376, 3, []⟩,
   ⟨p.entry + 379, 2, []⟩]

theorem keysDiscardedScope (e : Loaded load a) :
    Scoped os.profile a.b (keysDiscardedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 376) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 379) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem keysDiscarded (e : Loaded load a) (h : KeyState a 376 v s) :
    ∃ z, Runs a (keysDiscardedLog a.b) s z ∧
      KeyState a (if v &&& 4#64 ≠ 0#64 then 387 else 381) v z := by
  have c := h.sel.ready
  have p := c.here
  let u97 := opf6c104 s
  have r96 := site96 e p
  have p97 : At a u97 379 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r96
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.ne.eval u97.flags = decide (v &&& 4#64 ≠ 0#64) := by
    change Cc.ne.eval (Flags.logic .b ((Value.trunc .b s.regs.rcx) &&& 4#64)
      s.undefBit.1 s.flags) = _
    rw [byteTest4,h.value]
  have r := site97 e p97
  let dest := a.b.entry + BitVec.ofNat 64 (if v &&& 4#64 ≠ 0#64 then 387 else 381)
  let z := {u97 with rip := dest}
  have jump : op7506 u97 = z := by
    unfold op7506 z dest
    rw [cond,p97.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 379#64 + 2 + 6 = a.b.entry + BitVec.ofNat 64 387 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 387 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p97.pc] at r
  exact ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,h.sel.value⟩,h.value⟩


end Quic.OnLossTimer.X86_64
