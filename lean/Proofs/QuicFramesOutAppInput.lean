import Proofs.QuicFramesOutAppWords

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

variable {r : Address} {targets : ApplicationTargets}


set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

variable {word now : Word}

def appSlots (p : Profile) (b : Buffers) (q : State) (xs : List (Nat × Address)) :=
  (sharedOffset p+24,BitVec.ofNat 64 ((b.start+q.app.wire.length)%8))::
  (sharedOffset p+16,BitVec.ofNat 64 (1184-(b.start+q.app.wire.length)))::
  (sharedOffset p+8,q.app.gate.spaceFlags.toBitVec)::
  (sharedOffset p,BitVec.ofNat 64 b.connOffset)::xs

theorem appCell (p : Profile) (b : Buffers) (i : Nat) :
    scratchAt p b 0 + BitVec.ofNat 64 i = scratchAt p b i := by
  simp only [scratchAt,cell,Nat.add_zero,BitVec.ofNat_add,BitVec.add_assoc]

theorem Installed.appWord (bank : Installed p b m t slots) (g : Geometry p b)
    (actual : Views now t) {i : Nat} (fit : i ≤ 88) {v : Address}
    (member : (sharedOffset p+i,v) ∈ slots) :
    now (scratchAt p b 0 + BitVec.ofNat 64 i) = v := by
  rw [appCell,actual _ (subvalid g.scratch (g.sharedWord fit))]
  exact bank.value _ _ member

theorem Geometry.appRoomWord (g : Geometry p b) (fit : b.start+n ≤ 1184) :
    b.limit - b.atByte n = BitVec.ofNat 64 (1184-(b.start+n)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,g.limitNat,g.atByteNat fit];omega),
    g.limitNat,g.atByteNat fit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Installed.appInputs (bank : Installed p b m t (appSlots p b q slots))
    (g : Geometry p b) (h : DataView p b orig m q) (fields : Inputs b word)
    (view : Views word orig) (actual : Views now t) (fixed : FixedGate b q.app.gate)
    (unseen : ∀ i, q.app.changed i = none) :
    AppFrames.Registered.Inputs (appBuf p b q r targets) now := by
  have state {v : Address} (hit : inside b.state v 8) : now v = wordAt m v :=
    (actual _ (subvalid g.state hit)).trans (bank.arenaWord g hit)
  have pkt (d : Nat) (fit : d+8 ≤ 160) :
      now (b.packet+BitVec.ofNat 64 d) = wordAt m (b.packet+BitVec.ofNat 64 d) :=
    (actual _ (subvalid g.record (g.packetRead fit))).trans (bank.recordWord g (g.packetRead fit))
  have conn (i : Nat) (fit : i+8 ≤ 2520) := state (g.connectionRead fit)
  have gate := h.gateValues g fields view fixed
  have top := g.tableEnd
  have lo := g.connStart
  have hi := g.conn
  have bound := g.state
  simp only [Region.Valid,Buffers.state] at bound
  have initial (d : Nat) (fit : d+8 ≤ 1480) :
      now (address b.arena d) = word (address b.arena d) :=
    (h.appStable g bank).word g view actual (by omega) (fun i hi => g.fixedPrefix (by omega))
  have high (i : Nat) (low : 2128 ≤ i) (fit : i+8 ≤ 2520) :
      now (b.connection+BitVec.ofNat 64 i) = word (b.connection+BitVec.ofNat 64 i) :=
    h.appField g bank fit (by intro x;have := g.space;cases x <;> simp only [Field.index] <;> omega)
      view actual
  have limit : now (b.connection+2112) = word (b.connection+2112) :=
    h.appField g bank (i := 2112) (by decide)
      (by intro x;have := g.space;cases x <;> simp only [Field.index] <;> omega) view actual
  have atReq (d : Nat) (fit : d ≤ 88) (v : Address)
      (hit : (sharedOffset p+d,v) ∈ appSlots p b q slots) :=
    bank.appWord g actual fit hit
  refine ⟨?_,?_,?_,?_,?_,?_,(pkt 40 (by decide)).trans gate.flags,(pkt 48 (by decide)).trans gate.used,
    (conn 72 (by decide)).trans h.flags,?_,(congrArg BitVec.toNat limit).trans fields.limit,
    (congrArg BitVec.toNat (conn 2120 (by decide))).trans h.charged,
    (high 2128 (by decide) (by decide)).trans fields.rx,
    (high 2168 (by decide) (by decide)).trans fields.peer,
    (high 2184 (by decide) (by decide)).trans fields.first,
    (conn 2216 (by decide)).trans gate.count,(conn 2200 (by decide)).trans gate.capacity,
    (conn 2224 (by decide)).trans gate.flight,(conn 2232 (by decide)).trans gate.window,
    h.appChain g bank view actual fields.chain unseen⟩
  · have base : now b.arena = word b.arena := by simpa [address] using initial 0 (by decide)
    exact (congrArg BitVec.toNat base).trans fields.size
  · exact (congrArg BitVec.toNat (initial 928 (by decide))).trans fields.table
  · have base : now (scratchAt p b 0) = BitVec.ofNat 64 b.connOffset := by
      simpa using atReq 0 (by decide) (BitVec.ofNat 64 b.connOffset) (by simp [appSlots])
    exact (congrArg BitVec.toNat base).trans
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  · exact atReq 8 (by decide) q.app.gate.spaceFlags.toBitVec (by simp [appSlots])
  · have data := atReq 16 (by decide) (BitVec.ofNat 64 (1184-(b.start+q.app.wire.length)))
      (by simp [appSlots])
    exact (congrArg BitVec.toNat data).trans
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  · have data := atReq 24 (by decide) (BitVec.ofNat 64 ((b.start+q.app.wire.length)%8))
      (by simp [appSlots])
    exact (congrArg BitVec.toNat data).trans
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  · refine (conn 224 (by decide)).trans (h.retirement.trans ?_)
    change (q.app.retirement b.q).toBitVec = if q.app.pending then b.q.sequence.toBitVec else _
    unfold AppFrames.State.retirement
    split <;> rfl

end Quic.FramesOut.Registered
