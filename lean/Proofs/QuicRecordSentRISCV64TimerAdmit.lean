import Proofs.QuicRecordSentRISCV64TimerCode

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.SetLossTimer.RFC9002.RISCV64 (readSavedRegister)

theorem TimerReady.bound (h : TimerReady a s) (e : Loaded load a) :
    SetLossTimer.RFC9002.Registered.Binding a.calls.timer (mappedRead a.physical s) (fun _ => True) := by
  have keep (v : Address) (bs : List UInt8) {r : Region}
      (mem : r ∈ a.b.images .linuxRV) (within : inside r v bs.length)
      (before : SetLossTimer.RFC9002.Registered.Loaded (mappedRead a.physical a.initial)
        (fun _ => True) v bs) :
      SetLossTimer.RFC9002.Registered.Loaded (mappedRead a.physical s) (fun _ => True) v bs := by
    refine ⟨before.1,fun i hi => ⟨?_,trivial⟩⟩
    have hit := offset_in (e.geometry.executable mem) within hi
    exact (stableText e h.held.frame.1 ⟨_,mem,hit⟩).trans (before.2 i hi).1
  have timer : a.b.timerCode .linuxRV ∈ a.b.images .linuxRV := by simp [Buffers.images]
  constructor
  · apply keep _ _ timer _ e.timerBinding.timer
    rw [← e.located.timer]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · exact keep _ _ (by simp [Buffers.images])
      (timerInside e.located e.link e.incoming.1 e.geometry) e.timerBinding.caller
  · intro site mem
    apply keep _ _ timer _ (e.timerBinding.nested site mem)
    have all : ∀ z ∈ SetLossTimer.RFC9002.Artifact.nested .linuxRV,
        BitVec.ofInt 64 z.offset = BitVec.ofNat 64 z.offset.toNat ∧
        z.offset.toNat + (z.call ++ z.continuation).length ≤
          (SetLossTimer.RFC9002.Registered.fetchImage .linuxRV).length ∧
        0 < (z.call ++ z.continuation).length := by decide +kernel
    obtain ⟨diff,size,pos⟩ := all site mem
    change inside _ (a.calls.timer.base + BitVec.ofInt 64 site.offset) _
    rw [← e.located.timer,diff]
    exact inside_offset (e.geometry.executable timer) size pos

theorem TimerReady.enter_timer (h : TimerReady a s) (e : Loaded load a) :
    SetLossTimer.RFC9002.RISCV64.Admitted (timerCall h e) := by
  have pc := h.pc.trans (congrArg some e.located.timer)
  have ra : s.regs.get? .x1 = some a.calls.timer.ret := by
    rw [← e.located.resume]
    exact h.link
  have saved (i : Fin 5) : ∃ v, readSavedRegister s i = some v := by
    match i with
    | 0 => exact ⟨_,ra⟩
    | 1 => exact ⟨a.b.request,h.held.request⟩
    | 2 => exact ⟨a.b.conn a.x,h.held.conn⟩
    | 3 => exact ⟨BitVec.ofNat 64 a.x.flags,h.savedFlags⟩
    | 4 => exact ⟨a.b.state,h.held.state⟩
  exact ⟨timer_geometry e.located e.link e.incoming.1 e.geometry e.input,
    h.bound e,pc,h.sp_eq,h.input,h.output,ra,h.snapshot e,h.timer_store e,
    e.writeLinear _ _ (timer_writable e),h.timer_distinct e,
    e.timerAccess s h.held.frame.1.platform pc h.sp_eq ra h.input h.output saved⟩

end Quic.RecordSent.RISCV64
