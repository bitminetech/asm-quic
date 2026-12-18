import Proofs.QuicOnStreamFrameRISCV64Total

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem history_public {d : Invocation} {o : Owned a.input} {j : Owned d.input}
    {l : Load .linuxRV} (e : Loaded load a) (f : Loaded l d) (pub : Public .linuxRV o j) :
    ∃ ms, Scheduled o ms ∧ Scheduled j ms ∧ history a o ms = history d j ms := by
  have range : rangeLog a = rangeLog d := by
    unfold rangeLog
    rw [pub.span,pub.buffers]
  by_cases small : a.input.size.stop < StreamRead.streamLimit
  case neg =>
    have large : ¬ d.input.size.stop < StreamRead.streamLimit := by rw [← pub.span]; exact small
    refine ⟨[],fun sm => (small sm).elim,fun sm => (large sm).elim,?_⟩
    rw [history,history,middle,middle,if_neg small,if_neg large,range,pub.buffers]
  have small' : d.input.size.stop < StreamRead.streamLimit := by rw [← pub.span]; exact small
  have liftEq (ms : List SegmentAdd.Move) (eq : branch a o ms = branch d j ms) :
      history a o ms = history d j ms := by
    have peer : peerLog a = peerLog d :=
      Quic.PeerStream.RISCV64.history_public (a := template a) (d := template d) pub.directory
    rw [history,history,middle,middle,if_pos small,if_pos small',eq,peer,range,pub.buffers]
  have bypass (lhs : ¬ Active a.input) (rhs : ¬ Active d.input)
      (eq : branch a o [] = branch d j []) :
      ∃ ms, Scheduled o ms ∧ Scheduled j ms ∧ history a o ms = history d j ms :=
    ⟨[],fun _ h => (lhs h).elim,fun _ h => (rhs h).elim,liftEq _ eq⟩
  have off : (resolved a.input).offset = (resolved d.input).offset := pub.directory.offset
  have ptr : pointer a.input = pointer d.input := by
    unfold pointer selected
    rw [off,pub.buffers]
  by_cases z : (resolved a.input).offset = 0
  · apply bypass (fun h => h.1.1 z) (fun h => h.1.1 (off.symm.trans z))
    rw [branch,branch,← off,if_pos z,if_pos z,pub.buffers]
  have mask : already a.input = already d.input := pub.done z
  by_cases bit : already a.input = true
  · apply bypass (fun h => Bool.noConfusion (bit.symm.trans h.1.2))
      (fun h => Bool.noConfusion (bit.symm.trans (mask.trans h.1.2)))
    unfold branch location
    rw [← off,if_neg z,if_neg z,ptr,← mask,if_pos bit,if_pos bit,pub.buffers]
  have active : checkSize (resolved a.input) :=
    ⟨z,show already a.input = false by simpa using bit⟩
  obtain ⟨state,sz⟩ := pub.limits active
  have owner : connection a.input = connection d.input := by
    unfold connection conn
    rw [pub.directory.layout,pub.buffers]
  have keys : limitKey a.input .linuxRV = limitKey d.input .linuxRV := by
    unfold limitKey limitBuffers conn
    rw [state,sz,ptr,owner,pub.buffers]
  have err : creditError a.input = creditError d.input := by
    unfold creditError creditResult limits conn
    rw [state,sz]
  have traces : creditTrace a = creditTrace d := by
    unfold creditTrace
    rw [keys]
    have loc : a.calls.limits.actualEntry = d.calls.limits.actualEntry :=
      e.located.limits.symm.trans ((congrArg Buffers.limitsEntry pub.buffers).trans f.located.limits)
    unfold Quic.RxLimits.RISCV64.trace
    apply List.map_congr_left
    intro i _
    simp only [Quic.RxLimits.RISCV64.expectedObservation,Quic.RxLimits.RISCV64.Action.obs,loc]

  have body (ms : List SegmentAdd.Move)
      (eq : validation a o ms = validation d j ms) : history a o ms = history d j ms := by
    apply liftEq
    unfold branch location
    rw [← off,if_neg z,if_neg z,ptr,← mask,if_neg bit,if_neg bit,eq,pub.buffers]
  by_cases ok : creditError a.input = 0#64
  case neg =>
    refine ⟨[],fun _ h => (ok ((creditOK a.input).mpr h.2)).elim,
      fun _ h => (ok (err.trans ((creditOK d.input).mpr h.2))).elim,body _ ?_⟩
    rw [validation,validation,← err,if_neg ok,if_neg ok,traces,pub.buffers]
  have yes : Active a.input := ⟨active,(creditOK a.input).mp ok⟩
  have good : Active d.input :=
    ⟨⟨by rw [← off]; exact z,show already d.input = false by rw [← mask]; simpa using bit⟩,
     (creditOK d.input).mp (err.symm.trans ok)⟩
  have same := pub.clip yes
  have front : Registered.start a.input = Registered.start d.input :=
    congrArg SegmentAdd.Request.start same
  have both : ∃ ms, Scheduled o ms ∧ Scheduled j ms := by
    have iff : Inserts o ↔ Inserts j := by unfold Inserts; rw [same]
    by_cases take : Inserts o
    · exact commonSchedule o j e.geometry f.geometry pub small small' yes good take (iff.mp take)
    exact ⟨[],fun _ _ h => (take h).elim,fun _ _ h => (take (iff.mpr h)).elim⟩
  obtain ⟨ms,pa,pd⟩ := both
  refine ⟨ms,pa,pd,body _ ?_⟩
  rw [validation,validation,← err,if_pos ok,if_pos ok,traces,payload,payload]
  unfold changes location
  rw [same,ptr,front,pub.span,pub.buffers]

theorem verified : Equal (requirements machine) := by
  apply implements (m := machine) (fun x => history x.call x.owned) deterministic
  · intro l a h
    exact ⟨h.1.geometry,(h.2.1.create _ (CallFrame.start a.call).platform a.call.input.peer).heap⟩
  · intro l a h
    exact total h.1 h.2.1 h.2.2.1 h.2.2.2 a.owned
  · intro l a l' d e f pub
    exact history_public e.1 f.1 pub

theorem linux_equal : LinuxExpected := verified


end Quic.OnStreamFrame.RISCV64
