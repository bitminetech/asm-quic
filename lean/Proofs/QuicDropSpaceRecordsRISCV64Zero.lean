import Proofs.QuicDropSpaceRecordsAfter
import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Invoke

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

theorem zeroOutstanding (h : Grants g)
    (f : Config g (progress g.a.data g.a.q g.a.r g.a.r.count) m)
    (pc : At g m 176) (val : g.word m (slot g 120) = w (spaceOffset g.a.q.space)) :
    ∃ t, Chain g m (zeroRows g.key) t ∧ Config g (complete g.a.data g.a.q g.a.r) t ∧
      At g t (if g.a.r.count = 0 then 214 else 196) := by
  let d := progress g.a.data g.a.q g.a.r g.a.r.count
  let ptr := w (spaceOffset g.a.q.space) + connection g.key
  have loc : ptr+488 = outAt g (spaceOutstanding g.a.q) := by
    unfold ptr
    rw [BitVec.add_comm (w _)]
    change offset g.out g.a.q.connection + w (spaceOffset g.a.q.space) + w 488 = _
    rw [Registered.add,Registered.add];rfl
  have room : spaceOutstanding g.a.q+8 ≤ g.extent := by
    have bound : g.a.q.connection+2520 ≤ g.extent := h.valid.room
    have := h.valid.layout.spaceRoom
    omega
  have al : spaceOutstanding g.a.q%8 = 0 := by
    have start : g.a.q.connection = 1480 + 2520*g.layout.connectionIndex := h.valid.layout.connectionOffset
    unfold spaceOutstanding spaceOffset
    split <;> try split
    all_goals simp [Quic.Space.offset,Quic.Space.PacketNumberSpace.index] <;> omega
  have p176 := run176 h f.toFrame pc f.sp
  rw [val] at p176
  let s178 := assign g m 178 .x10 (w (spaceOffset g.a.q.space))
  have f178 : Current g d s178 := f.assignAt _ _ _ (by decide) (by decide)
  have r178_10 : s178.regs.get? .x10 = some (w (spaceOffset g.a.q.space)) := by
    simp (disch := decide) only [s178,assign,phase,read_put_other,read_put]
  have r178_9 : s178.regs.get? .x9 = some (connection g.key) := by
    simp (disch := decide) only [s178,assign,phase,read_put_other,read_put,f.base]
  have p178 := run178 h f178.toFrame (read_put _ _ _) r178_10 r178_9
  let s180 := assign g s178 180 .x10 ptr
  have f180 : Current g d s180 := f178.assignAt _ _ _ (by decide) (by decide)
  have pptr : s180.regs.get? .x10 = some ptr := by
    simp (disch := decide) only [s180,assign,read_put_other,read_put]
  have p180 := run180 h f180.toFrame (read_put _ _ _) pptr
    (by rw [loc];exact .inr ⟨_,room,al,rfl⟩) (by rw [loc];exact h.alignedRAM room al)
  rw [loc] at p180
  let s184 := put (writeState g (phase g s180 184) (spaceOutstanding g.a.q) 0) .PC (spot g 184)
  let cleared := complete g.a.data g.a.q g.a.r
  have f184 : Current g cleared s184 :=
    ((f180.set .nextPC (spot g 184) (by decide) (by decide)).update h room al (x := 0) (by decide)).set
      .PC (spot g 184) (by decide) (by decide)
  have base : s184.regs.get? .x9 = some (connection g.key) := by
    simp (disch := decide) only [s184,writeState,wordRegs,s180,s178,assign,phase,read_put_other,f.base]
  have hr : ring cleared g.a.q = g.a.r := (completeRing h.valid.layout g.a.data).trans h.valid.ring
  let a := assign g s184 188 .x31 (connection g.key+2047)
  have p := run184 h f184.toFrame (read_put _ _ _) base
  have fa : Current g cleared a := f184.assignAt _ _ _ (by decide) (by decide)
  have address : a.regs.get? .x31 = some (connection g.key+2047) := by
    simp (disch := decide) only [a,assign,read_put_other,read_put]
  have off : connection g.key+2047+169 = connection g.key+2216 := by simp [BitVec.add_assoc]
  obtain ⟨perm,al⟩ := h.header (j := 2216) (by decide) (by decide)
  have q := run188 h fa.toFrame (read_put _ _ _) address
    ⟨rfl,.inl (by rw [off];exact perm)⟩ (by rw [off];exact al)
  rw [off,fa.count h hr] at q
  let b := assign g a 192 .x5 (w g.a.r.count)
  have fb : Current g cleared b := fa.assignAt _ _ _ (by decide) (by decide)
  have size : b.regs.get? .x5 = some (w g.a.r.count) := by
    simp (disch := decide) only [b,assign,read_put_other,read_put]
  have small := h.valid.small.2.2
  have test : w g.a.r.count = 0#64 ↔ g.a.r.count = 0 := by
    constructor
    · intro e
      have same := congrArg BitVec.toNat e
      rw [wn small] at same;exact same
    · intro e;rw [e]
  by_cases zero : g.a.r.count = 0
  · rw [if_pos zero]
    have r := run192Taken h fb.toFrame (read_put _ _ _) size (test.mpr zero)
    refine ⟨_,p176.append (p178.append (p180.append (p.append (q.append r)))),⟨fb.hopTo 196 214,?_,?_,?_⟩,read_put _ _ _⟩
    all_goals simp (disch := decide) only [hop,go,b,a,s184,writeState,wordRegs,s180,s178,
      assign,phase,read_put_other,f.base,f.space,f.statePtr]
  · rw [if_neg zero]
    have r := run192Fall h fb.toFrame (read_put _ _ _) size (fun e => zero (test.mp e))
    refine ⟨_,p176.append (p178.append (p180.append (p.append (q.append r)))),⟨fb.goTo 196,?_,?_,?_⟩,read_put _ _ _⟩
    all_goals simp (disch := decide) only [hop,go,b,a,s184,writeState,wordRegs,s180,s178,
      assign,phase,read_put_other,f.base,f.space,f.statePtr]

end Quic.DropSpaceRecords.RISCV64
