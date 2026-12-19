import Proofs.QuicAckFrameRoute
import Proofs.QuicAckFrameRISCV64Finish

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)

noncomputable def history (b : Buffers) {x : Input} (hv : Valid x) :
    List (Observation CallLog) :=
  (entryLog b).map Observation.step ++
    if room x < 40 then
      (skipLog b ++ (answerLog b ++ exitLog b)).map Observation.step
    else
      buildLog b hv ++ (readyLog b ++ (answerLog b ++ exitLog b)).map Observation.step

structure Completed (a : Invocation) (z : Environment a) (x : Input)
    (hv : Valid x) (t : RAMMachine) : Prop where
  walk : Route engine .linuxRV a.b (children a z) (history a.b hv) a.initial t
  saved : ∃ m, Done 0 a m t
  reported : outcome a.b (original a) (bytes a t) x

theorem Completed.returned (e : Loaded l a) {z : Environment a} {hv : Valid x}
    (h : Completed a z x hv t) :
    First engine .linuxRV a.b (children a z) a.initial t ∧
    ∀ u, First engine .linuxRV a.b (children a z) a.initial u → t = u := by
  obtain ⟨_,d⟩ := h.saved
  exact h.walk.complete e.geometry.separate deterministic d.pc

theorem executeFrame (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x) :
    ∃ t, Completed a z x h.valid t := by
  obtain ⟨s,r,p,q⟩ := beginFrame e h
  have introRun : Route engine .linuxRV a.b (children a z) ((entryLog a.b).map Observation.step) a.initial s :=
    Route.block r.path (entryScope e)
  have last := (answerScope e).append (exitScope e)
  by_cases small : room x < 40
  · rw [afterTest,if_pos small] at p
    obtain ⟨t,w,d⟩ := skipFrame e p q.core
    refine ⟨t,?_,⟨_,d⟩,?_⟩
    · rw [history,if_pos small]
      exact introRun.append (Route.block w.path ((skipScope e).append last))
    · rw [d.view]
      have ref : reference x = .ok [] := by rw [reference,if_pos small]
      have result := packet.answer (x := x) (xs := []) e.geometry (packet.empty h.valid.offset q.view) ref
      simp only [List.isEmpty_nil,if_true] at result
      exact result
  · have ok := Nat.le_of_not_lt small
    obtain ⟨u,b,pu,c⟩ := buildFrame e z h p q ok
    obtain ⟨t,w,d⟩ := finishFrame e pu c
    refine ⟨t,?_,⟨_,d⟩,?_⟩
    · rw [history,if_neg small]
      exact introRun.append (b.append (Route.block w.path ((readyScope e).append last)))
    · have result := packet.answer (x := x) (xs := payload h.valid) e.geometry c.pkt (encoded h.valid ok)
      have ne : (payload h.valid).isEmpty = false := by
        have pos := (payload_fits h.valid ok).1
        cases eq : payload h.valid with
        | nil => rw [eq] at pos;exact (Nat.lt_irrefl _ pos).elim
        | cons => rfl
      rw [ne,if_neg (by decide)] at result
      rw [d.view]
      exact result

end Quic.AckFrame.RISCV64
