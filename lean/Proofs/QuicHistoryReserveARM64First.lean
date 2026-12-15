import Proofs.QuicHeapAllocRegion
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline

namespace Quic.HistoryReserve.ARM64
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

theorem outside (c : Call os) {r : Region} (mem : r ∈ c.d.b.images os.profile)
    {i : Nat} (bound : i < r.size) : Offset r.base i ≠ c.d.b.ret := by
  have valid := (c.d.valid.loaded r (List.mem_cons_of_mem _ mem)).1
  have inside : r.Contains (Offset r.base i) :=
    HeapAlloc.Registered.offset_in valid (a := r.base) (w := r.size)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ bound
  exact fun eq => c.d.valid.returnPC r mem (eq ▸ inside)

theorem codeSize (c : Call os) : (c.d.b.code os.profile).size = 412 := by cases os <;> rfl
theorem allocLength (c : Call os) : (c.d.b.allocText os.profile).size = 232 := by cases os <;> rfl
theorem freeLength (c : Call os) : (c.d.b.freeText os.profile).size = 240 := by cases os <;> rfl

abbrev Until (c : Call os) := Prefix advance (fun s => s.pc = c.d.b.ret)

theorem callerPC (c : Call os) (i : Site) : address c.d.b.entry i.val ≠ c.d.b.ret :=
  outside c (r := c.d.b.code os.profile) List.mem_cons_self (i := 4*i.val) (by
    rw [codeSize]
    have : i.val < 103 := i.isLt
    omega)

theorem allocPath (c : Call os) {es}
    (run : HeapAlloc.ARM64.Steps c.d.b.allocator es s t) : Until c s t := by
  induction run with
  | nil => exact .done _
  | @next s u t i es pc step _ ih =>
    refine .next ?_ (nativeStep step rfl rfl) ih
    rw [pc]
    exact outside c (r := c.d.b.allocText os.profile)
      (List.mem_cons_of_mem _ List.mem_cons_self) (i := 4*i.val) (by
        rw [allocLength]
        have : i.val < 58 := i.isLt
        omega)

theorem freePath (c : Call os) {es}
    (run : HeapFree.ARM64.Steps c.d.b.release es s t) : Until c s t := by
  induction run with
  | nil => exact .done _
  | @next s u t i es pc step _ ih =>
    refine .next ?_ (nativeStep step rfl rfl) ih
    rw [pc]
    exact outside c (r := c.d.b.freeText os.profile)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (i := 4*i.val) (by
        rw [freeLength]
        have : i.val < 60 := i.isLt
        omega)

theorem Route.first {es} (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s i pc live load _ =>
    refine .next ?_ (nativeStep (p := program c.d.b.entry) (.exec live load) rfl rfl) (.done _)
    rw [pc]
    exact callerPC c i
  | allocate _ _ steps _ _ => exact allocPath c steps
  | release _ _ steps _ _ => exact freePath c steps
  | append _ _ ih jh => exact ih.trans jh

end Quic.HistoryReserve.ARM64
