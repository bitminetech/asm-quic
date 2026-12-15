import Proofs.QuicHeapAllocRegion
import Expected.QuicStreamLostARM64
import Proofs.QuicStreamLostMemory
import Proofs.QuicStreamLostARM64Decode

namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}


theorem nativeStep {p : Program} (step : Step p s t) (none : p.externAt? s.pc = Option.none)
    (svc : p.svc = (program 0).svc) : advance s = some t := by
  have fetch : (program 0).fetchMem s.mem s.pc = p.fetchMem s.mem s.pc := by
    unfold Program.fetchMem
    rw [none]
    rfl
  cases step with
  | exec run hit =>
    rw [advance,if_pos run,fetch,hit]
    simp only [Program.evalInst,svc]
  | halt_unmapped run miss _ => rw [advance,if_pos run,fetch,miss]
  | extern _ hit => rw [none] at hit;cases hit
  | extern_fault _ hit => rw [none] at hit;cases hit

theorem codeSize (c : Call os) : (c.d.b.code os.profile).size = 144 := by cases os <;> rfl

abbrev Until (c : Call os) := Prefix advance (fun s => s.pc = c.d.b.ret)

theorem callerPC (c : Call os) (i : Site) : address c.d.b.entry i.val ≠ c.d.b.ret :=
  fun eq => c.d.valid.returnPC.1 (eq ▸
    (HeapAlloc.Registered.offset_in (r := c.d.b.code os.profile)
      (c.d.valid.loaded _ (by simp)).1 (a := c.d.b.entry)
      (w := (c.d.b.code os.profile).size) ⟨Nat.le_refl _,Nat.le_refl _⟩
      (show 4*i.val < (c.d.b.code os.profile).size by
        rw [codeSize];have : i.val < 36 := i.isLt;omega)))

open Quic.CrxTouches.Registered (Obs Chain)

theorem childPath (c : Call os) {base continuation : Address} {es : List Obs}
    (run : Chain (RangesAdd.ARM64.transition base continuation) s es t)
    (fetches : ∀ o ∈ es, (c.d.b.callee os.profile).Contains o.fetch.address) :
    Until c s t := by
  induction run with
  | nil => exact .done _
  | @next s u t o es step _ ih =>
    have hit := fetches o (by simp)
    have rest := ih (fun e he => fetches e (List.mem_cons_of_mem _ he))
    obtain ⟨_,live,ins,loaded,rfl,rfl⟩ := step
    refine .next (fun eq => c.d.valid.returnPC.2 (eq ▸ hit)) ?_ rest
    exact nativeStep (p := RangesAdd.ARM64.program base) (.exec live loaded) rfl rfl

theorem Route.first {es} (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s i pc live load _ =>
    refine .next ?_ (nativeStep (p := program c.d.b.entry) (.exec live load) rfl rfl) (.done _)
    rw [pc]
    exact callerPC c i
  | add _ _ steps fetches _ => exact childPath c steps fetches
  | append _ _ ih jh => exact ih.trans jh

end Quic.StreamLoss.ARM64
