import Expected.QuicLookupARM64
import Proofs.QuicLookupBounds
import Proofs.QuicSlotARM64Baseline

namespace Quic.Lookup.ARM64
open Arm64
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

variable {os : OS} {k : TableKind} {s t u : State} {es : List Obs}

abbrev Until (c : Call os k) := Prefix advance (fun s => s.pc = c.d.b.ret)

theorem atomic {p : Program} (none : p.externAt? s.pc = Option.none)
    (svc : p.svc = (program .connection 0).svc)
    {i : Instr} (live : s.status = .Running) (hit : p.fetchMem s.mem s.pc = some i) :
    advance s = some (p.evalInst i s) := by
  have same : (program .connection 0).fetchMem s.mem s.pc = p.fetchMem s.mem s.pc := by
    unfold Program.fetchMem
    rw [none]
    rfl
  rw [advance,if_pos live,same,hit]
  simp only [Option.map_some,Program.evalInst,svc]

theorem childPath (c : Call os k)
    (run : Slot.ARM64.Fetched (Slot.ARM64.program c.d.ch.actualEntry) s es t)
    (fetches : ∀ o ∈ es, (c.d.b.callee os.profile).Contains o.1) : Until c s t := by
  induction run with
  | done => exact .done _
  | @next s t rest i live hit tail ih =>
    have inside : (c.d.b.callee os.profile).Contains s.pc :=
      fetches (Slot.ARM64.observe s i) (by simp)
    refine .next (fun eq => c.d.valid.ret.2 (eq ▸ inside)) ?_
      (ih fun o ho => fetches o (List.mem_cons_of_mem _ ho))
    exact atomic rfl rfl live hit

theorem Route.first {c : Call os k} (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | one pc live loaded _ _ =>
    refine .next (fun eq => c.d.valid.ret.1 (eq ▸ pc)) ?_ (.done _)
    exact atomic rfl rfl live loaded
  | slot _ _ _ run fetches => exact childPath c run.2 fetches
  | append _ _ left right => exact left.trans right

end Quic.Lookup.ARM64
