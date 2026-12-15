import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Frame

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

theorem tick {i : Nat} {op : Instr} {e : Access} (hi : i < encodings.length)
    (pc : s.rip = addr c.d.b.entry (off ⟨i,hi⟩)) (live : s.ms = none)
    (loaded : Image c.d.b.entry s.mem) (decoded : inst ⟨i,hi⟩ = op)
    (obs : observe s op = e) (safe : Safe c.d.b e)
    (exec : step op s = t) : Route c s [.caller e] t := by
  subst t e op
  refine .one ?_ live (fetchImage _ _ _ loaded pc) safe
  have mem : c.d.b.code os.profile ∈ c.d.b.images os.profile := List.mem_cons_self
  have valid := (c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
  rw [codeSize] at valid
  rw [pc]
  exact inCode.mpr (contains valid (offsetFits ⟨i,hi⟩))

theorem Route.cons {head : Event} {tail} (step : Route c s [head] u) (after : Route c u tail t) :
    Route c s (head::tail) t := .append step after

theorem canonicalAt (c : Call os) (i : Nat) (hi : i < 468) :
    canonical (addr c.d.b.entry i) = true := by
  have mem : c.d.b.code os.profile ∈ c.d.b.images os.profile := List.mem_cons_self
  exact codeCanonical c mem (contains (c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
    (by rw [codeSize];exact hi))


end Quic.HistoryReserve.X86_64
