import Proofs.QuicLookupARM64Admit

namespace Quic.Lookup.ARM64
open Arm64
open Quic.Slot (TableKind)
open Quic.Baseline (Region Address)
open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.HeapAlloc.Registered (inside)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
variable {os : OS} {k : TableKind} {c : Call os k} {s t u : State}


open Quic.Slot.Registered (Obs)
theorem Route.cons {head : Obs} {tail} (step : Route c s [head] t) (after : Route c t tail u) :
    Route c s (head::tail) u := .append step after

theorem tick {i : Nat} {op : Instr} {e : Obs} (hi : i < (words k).length)
    (pc : s.pc = address c.d.b.entry i) (live : s.status = .Running)
    (f : Kept c s) (decoded : instruction k i = op) (obs : observe s op = e)
    (step : (program k c.d.b.entry).evalInst op s = t)
    (rd : ∀ a w, e.2.1 = some (a,w) → inside (c.d.b.frame os.profile) a w)
    (wr : ∀ a w, e.2.2 = some (a,w) → inside (c.d.b.frame os.profile) a w) :
    Route c s [e] t := by
  subst e t op
  refine .one ?_ live ?_ rd wr
  · rw [pc]
    have width : (words k).length = 13 := by cases k <;> rfl
    exact member (r := c.d.b.code os.profile k) (i := 4*i) (c.d.valid.code _ (by simp)).1
      (by rw [codeWidth];omega)
  · rw [pc]
    exact fetchAt k (callerImage f) ⟨i,hi⟩

theorem quiet {i : Nat} {op : Instr} (hi : i < (words k).length)
    (pc : s.pc = address c.d.b.entry i) (live : s.status = .Running)
    (f : Kept c s) (decoded : instruction k i = op)
    (idle : observe s op = (s.pc,none,none))
    (step : (program k c.d.b.entry).evalInst op s = t) :
    Route c s [(address c.d.b.entry i,none,none)] t :=
  tick hi pc live f decoded (idle.trans (by rw [pc])) step
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

end Quic.Lookup.ARM64
