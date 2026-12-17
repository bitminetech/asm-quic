import Proofs.QuicOnOpenStreamProgress
import Proofs.QuicOnOpenStreamArena

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt)

variable {p : Profile} {l : Load p} {c : Calls p} {b : Buffers} {x : Input} {mem m : Bytes}

theorem View.region (h : View b mem m) {r : Region} (valid : r.Valid)
    (which : r = b.input ∨ r = b.arena ∨ r = b.list) :
    Mirror r.size (view mem r.base) (view m r.base) := by
  intro i hi
  have pos := offset_nat valid (d := i) (w := 1) hi (by decide)
  have hit : r.Contains (r.base + BitVec.ofNat 64 i) := by
    unfold Region.Contains
    rw [pos]
    omega
  have atByte := h (r.base + BitVec.ofNat 64 i) (by rcases which with rfl|rfl|rfl <;> simp [hit])
  rw [pos] at atByte
  exact atByte

theorem View.transfer (h : View b mem m) (g : Geometry p b) (a : Agrees b m x) :
    Agrees b mem x := by
  refine ⟨a.valid,a.extent,a.capacity,?_,?_,?_⟩
  · intro i hi
    exact (h.region g.state (by simp) i hi).trans (a.state i hi)
  · intro i hi
    exact (h.region g.event (by simp) i hi).trans (a.event i hi)
  · intro i hi
    exact (h.region g.actions (by simp) i hi).trans (a.actions i hi)

theorem read_view (m : Bytes) (base : Address) (d n : Nat) :
    readLE (view m base) d n = readLE m (base.toNat+d) n := by
  apply StreamDropRx.readLE_agree
  intro i hi
  simp only [view, Nat.add_assoc]

theorem Agrees.stateRead (h : Agrees b mem x) (g : Geometry p b) {d n : Nat}
    (fit : d + n ≤ b.extent) (pos : 0 < n) :
    readLE mem (b.state + BitVec.ofNat 64 d).toNat n = readLE x.arena d n := by
  have nat := offset_nat g.state fit pos
  change (b.state + BitVec.ofNat 64 d).toNat = _ at nat
  rw [nat, ← read_view]
  exact Mirror.read h.state d n fit

theorem Agrees.handle (h : Agrees b mem x) (g : Geometry p b) :
    wordAt mem (b.event + 16) = x.handle := by
  have eq : (b.event + 16).toNat = b.event.toNat + 16 :=
    offset_nat g.event (d := 16) (w := 8) (by change 16+8 ≤ 32; decide) (by decide)
  rw [wordAt,eq,← read_view]
  exact congrArg (BitVec.ofNat 64) (Mirror.read h.event 16 8 (by decide))

theorem Agrees.size (h : Agrees b mem x) : 1480 + x.connections * 2520 < b.extent := by
  rw [h.extent]
  exact h.valid.table_fit

theorem Agrees.fields (h : Agrees b mem x) (g : Geometry p b) :
    wordAt mem (b.state + 912) = 1480 ∧
    wordAt mem (b.state + 920) = BitVec.ofNat 64 x.connections := by
  have := h.size
  constructor
  · change BitVec.ofNat 64 (readLE mem (b.state + BitVec.ofNat 64 912).toNat 8) = _
    rw [h.stateRead g (by omega) (by decide),h.valid.table]
    rfl
  · change BitVec.ofNat 64 (readLE mem (b.state + BitVec.ofNat 64 920).toNat 8) = _
    rw [h.stateRead g (by omega) (by decide),h.valid.count]

def rawHeader (mem : Bytes) (v : Address) : Slot.Header :=
  ⟨BitVec.ofNat 32 (readLE mem v.toNat 4),
    BitVec.ofNat 32 (readLE mem (v.toNat + 4) 4)⟩

def inputs (x : Input) (header : Address → Slot.Header) : Slot.Registered.Inputs :=
  {lookupValues x with header}

theorem Agrees.headers (h : Agrees b mem x) (g : Geometry p b) {header : Address → Slot.Header}
    (read : ∀ off : Address, (b.state + off).toNat + 8 ≤ 2^64 →
      header off = rawHeader mem (b.state + off)) :
    Slot.Registered.Agrees (lookupValues x) (inputs x header) := by
  have ok (valid : (lookupValues x).valid) :
      x.header (lookupValues x).offset = header (lookupValues x).offset := by
    change Slot.index x.handle < (BitVec.ofNat 64 x.connections).toNat at valid
    rw [h.valid.count_eq] at valid
    have bound := h.valid.connBound
    have extent := h.size
    let off := (lookupValues x).offset
    have offNat : off.toNat = 1480 + Slot.index x.handle * 2520 := by
      change (BitVec.ofNat 64 (1480 + Slot.index x.handle * 2520)).toNat = _
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have fit : off.toNat + 8 ≤ b.extent := by omega
    have pos : (b.state + off).toNat = b.state.toNat + off.toNat := by
      simpa only [Buffers.arena,BitVec.ofNat_toNat,BitVec.setWidth_eq] using
        offset_nat g.state (d := off.toNat) (w := 8) fit (by decide)
    have room : b.state.toNat + b.extent ≤ 2^64 := g.state
    change x.header off = header off
    rw [read off (by omega),rawHeader,pos, Nat.add_assoc,← read_view,← read_view]
    rw [Mirror.read h.state off.toNat 4 (by omega),Mirror.read h.state (off.toNat+4) 4 (by omega)]
    rfl
  exact ⟨rfl,rfl,rfl,rfl,fun v => congrArg Slot.Header.generation (ok v),
    fun v _ => congrArg Slot.Header.inUse (ok v)⟩

def lookupData (link : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (g : Geometry p b) (h : Agrees b mem x)
    (header : Address → Slot.Header) : Lookup.Data p .connection where
  b := b.connBuffers p
  e := connSite p
  w := loan b p
  l := c.conn
  ch := c.slot
  valid := g.lookupGeo
  v := inputs x header
  layout := by
    refine ⟨g.stateAlign,g.state,by change 1480 % 8 = 0; decide,by change 1480 ≤ 1480; decide,rfl,?_⟩
    change 1480 + (BitVec.ofNat 64 x.connections).toNat * 2520 ≤ b.extent
    rw [h.valid.count_eq]
    exact Nat.le_of_lt h.size
  pc := loc.lookup.symm
  resume := (return_sites link loc caller).1
  origin := link.identities.1
  incoming := (conn_site p).1
  call := link.identities.2.1
  slide := link.slotSlide
  callee := link.slotEntry
  nested := link.slotSite
  target := loc.slot.symm

end Quic.OnOpenStream.Registered
