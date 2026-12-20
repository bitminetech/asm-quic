import Proofs.QuicAppFramesWriterChange

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.StreamRead (address)

set_option maxRecDepth 30000
set_option maxHeartbeats 700000

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {prior now : Word}
    {header payload : Nat → Prop} {job : Stream} {s : State} {calls : Calls p} {layout : WriterMap p}
    {x : Slot} {xs : List Slot} {slots : List (Nat × Address)}

theorem DataView.room (h : DataView p b orig m s xs) : s.wire.length ≤ b.q.room := by
  have ok := h.within.room
  simp only [readRequest,request] at ok
  exact ok

theorem DataView.writer (h : DataView p b orig m s (StreamSlot job :: xs))
    (g : Geometry p b) (child : StreamOut.Registered.Geometry p (writer b calls layout s job))
    (hx : StreamSlot job ∈ b.slots) (bank : Installed p b m t slots)
    (later : ∀ y ∈ xs, y ∈ b.slots ∧ y.index ≠ job.source.slot)
    (result : WriterResult p b calls layout s job t u) :
    DataView p b orig u (AppFrames.visit (readRequest b orig) s (.assigned job)) xs := by
  have room := h.room
  have keep : DataKeep p b orig u := by
    intro v hv
    exact (g.writerOutside room hx result hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.2).trans
      (bank.keep h.keep v hv)
  have conn (d : Nat) (fit : d+8 ≤ 2120) :
      wordAt u (b.connection + BitVec.ofNat 64 d) = wordAt m (b.connection + BitVec.ofNat 64 d) :=
    (result.keep.conn child (d := d) (by omega) (.inl fit)).trans
      (bank.connectionWord g (d := d) (by omega))
  have gate : GateValues b u (runStream b.q s job).gate := by
    have same : (runStream b.q s job).gate.spaceFlags = b.gate.spaceFlags :=
      result.gate.constant.trans h.gate.constant
    refine ⟨result.gate.flags,result.gate.used,result.gate.count,result.gate.capacity,
      result.gate.flight,result.gate.window,?_,same⟩
    rw [same,← h.gate.constant,← h.gate.space]
    apply sameWord g.args (g.requestRead (d := 8) (by decide))
    intro v hv
    have hit := g.protectedRead (by simp [Buffers.inputs]) hv
    exact (keep _ hit).trans (h.keep _ hit).symm
  have size : wordAt u b.arena = wordAt m b.arena :=
    (result.keep.size child).trans (sameWord g.state g.startWord (fun _ => bank.state g))
  have table := result.table g child hx bank
  have within := h.within.visit (.assigned job)
  have streamEq : runStream (readRequest b orig) s job = runStream b.q s job := by
    simp only [runStream,source,readRequest,request,State.room]
  simp only [AppFrames.visit,streamEq] at within ⊢
  refine ⟨within,keep,gate,
    (congrArg BitVec.toNat size).trans h.size,(congrArg BitVec.toNat table).trans h.table,
    (conn 72 (by decide)).trans h.flags,(conn 224 (by decide)).trans h.retirement,
    (congrArg BitVec.toNat (conn 2112 (by decide))).trans h.limit,result.delivered.charged,
    ?_,?_,result.delivered.packet,result.wire g hx bank room h.wire,?_⟩
  · exact chainWords h.chain.2.2 (fun y hy =>
      result.other g child hx bank (later y hy).1 (later y hy).2)
  · intro i delta eq
    change (if i = job.source.slot then some ⟨(runStream b.q s job).flags,
        (runStream b.q s job).losses,(runStream b.q s job).sent⟩ else s.changed i) = some delta at eq
    split at eq
    next he =>
      subst i
      cases eq
      exact ⟨⟨_,hx,rfl⟩,result.delivered.flags,result.delivered.sent,
        result.delivered.losses.count,result.delivered.losses.first,result.delivered.losses.stop⟩
    next he =>
      obtain ⟨⟨y,hy,rfl⟩,previous⟩ := h.changed i delta eq
      exact ⟨⟨y,hy,rfl⟩,(result.other g child hx bank hy he).updated previous⟩
  · intro i hi
    exact (g.writerPrior room hx result (i := i) (by omega)).trans
      ((bank.wire g (g.leading hi)).trans (h.leading i hi))

end Quic.AppFrames.Registered
