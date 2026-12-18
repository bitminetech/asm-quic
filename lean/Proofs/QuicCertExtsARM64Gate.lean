import Proofs.QuicCertExtsARM64Round

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


def fieldOffset : Site → Nat
  | .wrapper => 88
  | .item => 160
  | .oid => 220
  | .field => 424
  | .octets => 508

def gateLog (b : Buffers) : Site → List Event
  | .wrapper => [⟨b.entry + 84,4,[]⟩]
  | .item => [⟨b.entry + 156,4,[]⟩]
  | .oid => [⟨b.entry + 216,4,[]⟩]
  | .field => [⟨b.entry + 420,4,[]⟩]
  | .octets => [⟨b.entry + 504,4,[]⟩]

theorem gateScope (e : Loaded load a) (j : Site) :
    Scoped os.profile a.b (gateLog a.b j) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  cases j
  · refine Scoped.cons (g.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 420) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 504) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty

theorem gate (e : Loaded load a) (j : Site) {i n : Nat} {value : Address}
    (c : Ready a s (returnOffset j) i n) (status : reg s 0 = value) :
    ∃ t, Runs a (gateLog a.b j) s t ∧ Ready a t (if value ≠ 0 then 728 else fieldOffset j) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem := by
  have h := c.active
  have p := h.atPC
  let dest := a.b.entry + BitVec.ofNat 64 (if value ≠ 0 then 728 else fieldOffset j)
  let t := { s with pc := dest }
  have kept : Kept s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨t,?_,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl⟩
  cases j
  · have step := site21 e p
    have eq : opb5001420 s = t := by
      unfold opb5001420 t dest
      rw [status,p.pc]
      by_cases zero : value = 0
      · rw [if_neg (show ¬ value ≠ 0 from fun h => h zero),zero,if_neg (by decide),BitVec.add_assoc]; rfl
      · have eq : (value == 0#64) = false := beq_eq_false_iff_ne.mpr zero
        rw [eq,if_pos (by decide),if_pos zero,BitVec.add_assoc];rfl
    rw [eq] at step
    exact step
  · have step := site39 e p
    have eq : opb50011e0 s = t := by
      unfold opb50011e0 t dest
      rw [status,p.pc]
      by_cases zero : value = 0
      · rw [if_neg (show ¬ value ≠ 0 from fun h => h zero),zero,if_neg (by decide),BitVec.add_assoc]; rfl
      · have eq : (value == 0#64) = false := beq_eq_false_iff_ne.mpr zero
        rw [eq,if_pos (by decide),if_pos zero,BitVec.add_assoc];rfl
    rw [eq] at step
    exact step
  · have step := site54 e p
    have eq : opb5001000 s = t := by
      unfold opb5001000 t dest
      rw [status,p.pc]
      by_cases zero : value = 0
      · rw [if_neg (show ¬ value ≠ 0 from fun h => h zero),zero,if_neg (by decide),BitVec.add_assoc]; rfl
      · have eq : (value == 0#64) = false := beq_eq_false_iff_ne.mpr zero
        rw [eq,if_pos (by decide),if_pos zero,BitVec.add_assoc];rfl
    rw [eq] at step
    exact step
  · have step := site105 e p
    have eq : opb50009a0 s = t := by
      unfold opb50009a0 t dest
      rw [status,p.pc]
      by_cases zero : value = 0
      · rw [if_neg (show ¬ value ≠ 0 from fun h => h zero),zero,if_neg (by decide),BitVec.add_assoc]; rfl
      · have eq : (value == 0#64) = false := beq_eq_false_iff_ne.mpr zero
        rw [eq,if_pos (by decide),if_pos zero,BitVec.add_assoc];rfl
    rw [eq] at step
    exact step
  · have step := site126 e p
    have eq : opb5000700 s = t := by
      unfold opb5000700 t dest
      rw [status,p.pc]
      by_cases zero : value = 0
      · rw [if_neg (show ¬ value ≠ 0 from fun h => h zero),zero,if_neg (by decide),BitVec.add_assoc]; rfl
      · have eq : (value == 0#64) = false := beq_eq_false_iff_ne.mpr zero
        rw [eq,if_pos (by decide),if_pos zero,BitVec.add_assoc];rfl
    rw [eq] at step
    exact step

end Quic.CertExts.ARM64
