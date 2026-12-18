import Proofs.QuicCertExtsRISCV64Round

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def fieldOffset : Site → Nat
  | .wrapper => 76
  | .item => 126
  | .oid => 170
  | .field => 324
  | .octets => 388

def gateLog (b : Buffers) : Site → List Event
  | .wrapper => [⟨b.entry + 72,4,[]⟩]
  | .item => [⟨b.entry + 122,4,[]⟩]
  | .oid => [⟨b.entry + 166,4,[]⟩]
  | .field => [⟨b.entry + 322,2,[]⟩]
  | .octets => [⟨b.entry + 386,2,[]⟩]

theorem gateScope (e : Loaded load a) (j : Site) :
    Scoped .linuxRV a.b (gateLog a.b j) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  cases j
  · refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 122) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 166) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 322) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 386) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty

open Quic.HeapFree.RISCV64 (Condition)

def gateDelta : Site → BitVec 13
  | .wrapper => 490
  | .item => 440
  | .oid => 396
  | .field => 240
  | .octets => 176

theorem Kept.jump {off : Nat} {pc dest : Address} : Kept s (jumpStep pc off s dest) := by
  constructor <;> intro z h <;> exact jump_keeps h (by decide) (by decide)

theorem Kept.skip {off : Nat} {pc : Address} : Kept s (skipStep pc off s) := by
  constructor <;> intro z h <;> exact skip_keeps h (by decide) (by decide)

theorem gate (e : Loaded load a) (j : Site) {i n : Nat} {value : Address}
    (c : Ready a s (returnOffset j) i n) (status : HasWord s 10 value) :
    ∃ t, Runs a (gateLog a.b j) s t ∧ Ready a t (if value ≠ 0 then 562 else fieldOffset j) i n ∧
      Kept s t ∧ bytes a t = bytes a s := by
  have h := c.active
  have p : At (a := a) load s (returnOffset j) := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨run,after⟩ := one_branch e p (by cases j <;> decide) (lhs := 10) (rhs := 0) (target := 562)
    .ne (gateDelta j) value 0 (.inr (validReg _ (by decide))) (.inl rfl)
    status rfl (by cases j <;> rfl) (pc_relative _ _ (by cases j <;> rfl)) (by decide)
  have next : returnOffset j + instructionWidth (returnOffset j) = fieldOffset j := by cases j <;> rfl
  simp only [Condition.holds,decide_eq_true_eq,next] at run after
  by_cases bad : value ≠ 0
  · rw [if_pos bad] at run after ⊢
    have kept : Kept s (jumpStep load.actualEntry (returnOffset j) s (address load.actualEntry 562)) := .jump
    refine ⟨_,?_,kept.ready c (kept.live h ?_ (h.frame.mem after.frame rfl) h.bank),kept,rfl⟩
    · cases j <;> simp only [returnOffset,observe,e.width] at run <;> unfold gateLog <;>
        rw [e.link.current] <;> exact run
    · rw [e.link.current]; simpa only [if_pos bad] using after.pc
  · rw [if_neg bad] at run after ⊢
    have kept : Kept s (skipStep load.actualEntry (returnOffset j) s) := .skip
    refine ⟨_,?_,kept.ready c (kept.live h ?_ (h.frame.mem after.frame rfl) h.bank),kept,rfl⟩
    · cases j <;> simp only [returnOffset,observe,e.width] at run <;> unfold gateLog <;>
        rw [e.link.current] <;> exact run
    · rw [e.link.current]; simpa only [if_neg bad] using after.pc

end Quic.CertExts.RISCV64
