import Proofs.QuicStreamOutWriterKeep

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamFrame.Registered (Effect address_add)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {layout : WriterMap p} {calls : Calls p}
    {q : State} {job : Transfer} {orig m t u : Bytes} {r : StreamFrame.Result}
    {slots : List (Nat × Address)} {i : Nat}

def emitted : StreamFrame.Result → List UInt8
  | .sent _ xs => xs
  | _ => []

def afterGate (q : State) : StreamFrame.Result → MayElicit.Input
  | .sent _ _ => nextGate q.gate
  | _ => q.gate

def afterFrame (b : Buffers) (q : State) (job : Transfer) (r : StreamFrame.Result) : State :=
  {q with
    gate := afterGate q r
    packet := r.packet (request b.q q job.offset job.count job.fin) q.packet
    wire := q.wire ++ emitted r}

theorem attemptFrame (b : Buffers) (orig : Bytes) (q : State) (job : Transfer) :
    attempt b.q (originalView b orig) q job.offset job.count job.fin =
    match frameResult b orig q job with
    | .sent plan xs => some (afterFrame b q job (.sent plan xs),plan)
    | _ => none := by
  unfold attempt
  dsimp only
  unfold frameResult
  cases StreamFrame.reference (request b.q q job.offset job.count job.fin)
    (originalView b orig).metadata (originalView b orig).payload <;> rfl

theorem afterWithin (h : Within b.q q) (eq : frameResult b orig q job = r) :
    Within b.q (afterFrame b q job r) := by
  cases r with
  | sent plan xs =>
    have ok := attemptFrame b orig q job
    rw [eq] at ok
    have done := written h ok
    exact ⟨done.room,done.slots⟩
  | deferred | tooSmall | invalid =>
    simpa only [afterFrame,afterGate,emitted,List.append_nil,StreamFrame.Result.packet] using h

structure WriterChange (p : Profile) (b : Buffers) (q : State) (job : Transfer)
    (r : StreamFrame.Result) (m u : Bytes) : Prop where
  outside : ∀ v, ¬ b.record.Contains v → ¬ b.wire.Contains v →
    ¬ (b.scratch p).Contains v → u v.toNat = m v.toNat
  prior : ∀ i < b.q.skip+q.wire.length,
    u (address b.output i).toNat = m (address b.output i).toNat
  packet : ∀ i < 160, packetAt b (byteView u) i =
    r.packet (request b.q q job.offset job.count job.fin) (packetAt b (byteView m)) i
  appended : StreamRead.snapshot (byteView u) (b.atByte q.wire.length) (emitted r).length = emitted r

theorem Installed.writerChange (bank : Installed p b m t slots) (g : Geometry p b)
    (room : q.wire.length ≤ b.q.room)
    (h : Effect p (writer b calls layout q job) t u r) :
    WriterChange p b q job r m u := by
  refine ⟨fun v pkt wire st => (g.writerOutside room h pkt wire st).trans (bank.outside v st),?_,?_,?_⟩
  · intro i hi
    have fit : i < b.wire.size := by change i < b.q.skip+b.q.room;omega
    exact (g.writerPrior room h hi).trans
      (bank.wire g (offset_in g.wire (includes (Nat.le_refl b.wire.size)) fit))
  · intro i hi
    have eq : packetAt b (byteView t) i = packetAt b (byteView m) i :=
      congrArg UInt8.toBitVec (bank.record g (g.recordHit hi))
    refine (h.delivered.packet i hi).trans ?_
    change r.packet (request b.q q job.offset job.count job.fin) (packetAt b (byteView t)) i = _
    cases r <;> simp only [StreamFrame.Result.packet,AddRef.append,eq]
  · cases r with
    | sent plan xs =>
      have output := h.delivered.output plan xs rfl
      rw [writerCursor] at output
      exact output
    | deferred | tooSmall | invalid => rfl

namespace WriterChange
variable (h : WriterChange p b q job r m u) (g : Geometry p b)
include h

theorem wire (prior : WireView b m q.wire) : WireView b u (q.wire ++ emitted r) := by
  intro i hi
  by_cases before : i < q.wire.length
  · rw [List.getElem_append_left before,← prior _ before]
    change u (address (address b.output b.q.skip) i).toNat =
      m (address (address b.output b.q.skip) i).toNat
    rw [address_add]
    exact h.prior _ (by omega)
  · rw [List.getElem_append_right (by omega)]
    rw [List.length_append] at hi
    have pos : i-q.wire.length < (emitted r).length := by omega
    have atIndex := congrArg (fun xs : List UInt8 => xs[i-q.wire.length]?) h.appended
    simp [StreamRead.snapshot,byteView,List.getElem?_eq_getElem,pos,atByte_add,
      Nat.add_sub_of_le (by omega : q.wire.length ≤ i)] at atIndex
    exact atIndex

theorem published (prior : PacketView b m q.packet) :
    PacketView b u (afterFrame b q job r).packet := by
  intro i hi
  rw [h.packet _ hi]
  cases r <;> simp only [afterFrame,StreamFrame.Result.packet,AddRef.append,prior i hi]

include g

theorem state {v : Address} (hit : b.state.Contains v) : u v.toNat = m v.toNat :=
  h.outside v (fun x => g.recordState v x hit) (g.stateWire v hit) fun x =>
    (List.pairwise_cons.mp g.apart).1 _ (by simp) _ hit (submem (Geometry.scratchStack _ _) x)

theorem packetUnchanged (stopped : ∀ plan xs, r ≠ .sent plan xs)
    {v : Address} (hit : b.record.Contains v) : u v.toNat = m v.toNat := by
  let i := v.toNat - b.packet.toNat
  change b.packet.toNat ≤ v.toNat ∧ v.toNat < b.packet.toNat+160 at hit
  have lt : i < 160 := by unfold i;omega
  have loc : address b.packet i = v := by
    apply BitVec.eq_of_toNat_eq
    rw [show (address b.packet i).toNat = b.packet.toNat+i from
      offset_nat g.record (d := i) (w := 1) lt (by decide)]
    exact Nat.add_sub_of_le hit.1
  have same := h.packet i lt
  cases r with
  | sent plan xs => exact (stopped plan xs rfl).elim
  | deferred | tooSmall | invalid =>
    simp only [StreamFrame.Result.packet,packetAt,loc] at same
    exact congrArg UInt8.ofBitVec same

theorem flags (old : wordAt m (b.packet+40) = q.gate.packetFlags.toBitVec) :
    wordAt u (b.packet+40) = (afterGate q r).packetFlags.toBitVec := by
  cases r with
  | sent plan xs =>
    apply packetWord g (d := 40) (by decide)
    intro j hj
    rw [h.packet _ (by omega)]
    simp only [StreamFrame.Result.packet,if_pos (by omega : 40 ≤ 40+j ∧ 40+j < 48),
      Nat.add_sub_cancel_left]
    rfl
  | deferred | tooSmall | invalid =>
    exact (sameWord g.record (v := b.packet+40) (inside_offset g.record
      (d := 40) (by change 40+8 ≤ 160;decide) (by decide))
      (fun _ hit => h.packetUnchanged g (by intro _ _ bad;cases bad) hit)).trans old

theorem used (old : wordAt m (b.packet+48) = q.gate.referenceCount.toBitVec) :
    wordAt u (b.packet+48) = (afterGate q r).referenceCount.toBitVec := by
  cases r with
  | sent plan xs =>
    apply packetWord g (d := 48) (by decide)
    intro j hj
    rw [h.packet _ (by omega)]
    have inc : BitVec.ofNat 64 (q.gate.referenceCount.toNat + 1) =
        (nextGate q.gate).referenceCount.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp [nextGate,UInt64.toNat_add]
    simp only [StreamFrame.Result.packet,if_neg (by omega : ¬ (40 ≤ 48+j ∧ 48+j < 48)),
      AddRef.append,AddRef.countOffset,if_pos (by omega : 48 ≤ 48+j ∧ 48+j < 48+8),
      Nat.add_sub_cancel_left]
    rw [afterGate,← inc];rfl
  | deferred | tooSmall | invalid =>
    exact (sameWord g.record (v := b.packet+48) (inside_offset g.record
      (d := 48) (by change 48+8 ≤ 160;decide) (by decide))
      (fun _ hit => h.packetUnchanged g (by intro _ _ bad;cases bad) hit)).trans old

end WriterChange
end Quic.StreamOut.Registered
