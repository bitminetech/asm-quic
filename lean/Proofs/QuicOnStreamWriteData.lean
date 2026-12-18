import Proofs.QuicOnStreamWriteProgress


set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace Quic.OnStreamWrite

open Quic.HeapAlloc
open Quic.StreamDropRx (readLE_agree)

def Mirror (n : Nat) (a b : Bytes) := ∀ i < n, a i = b i

variable {x : Input} {n : Nat} {m r a b : Bytes}

theorem Mirror.read (h : Mirror n a b) (p w : Nat) (fit : p + w ≤ n) :
    readLE a p w = readLE b p w := by
  apply readLE_agree
  exact fun i hi => h _ (by omega)

end Quic.OnStreamWrite

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt)

variable {p : Profile} {l : Load p} {c : Calls p} {b : Buffers} {x : Input} {mem m : Bytes}

theorem View.region (h : View b mem m) {r : Region} (valid : r.Valid)
    (which : r = b.input ∨ r = b.arena) :
    Mirror r.size (view mem r.base) (view m r.base) := by
  intro i hi
  have pos := offset_nat valid (d := i) (w := 1) hi (by decide)
  have hit : r.Contains (r.base + BitVec.ofNat 64 i) := by
    unfold Region.Contains
    rw [pos]
    omega
  have atByte := h (r.base + BitVec.ofNat 64 i) (by rcases which with rfl|rfl <;> simp [hit])
  rw [pos] at atByte
  exact atByte

theorem View.transfer (h : View b mem m) (g : Geometry p b) (a : Agrees b m x) :
    Agrees b mem x := by
  refine ⟨a.valid,a.extent,a.size,?_,?_⟩
  · intro i hi
    exact (h.region g.state (by simp) i hi).trans (a.state i hi)
  · intro i hi
    exact (h.region g.event (by simp) i hi).trans (a.event i hi)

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
    offset_nat g.event (d := 16) (w := 8) (by change 16+8 ≤ b.eventSize; have := h.room; omega) (by decide)
  rw [wordAt,eq,← read_view]
  exact congrArg (BitVec.ofNat 64) (Mirror.read h.event 16 8 (by have := h.room; omega))

theorem Agrees.table_fit (h : Agrees b mem x) :
    x.table.toNat + x.streams.toNat * 352 ≤ b.extent := by
  rw [h.extent]
  exact h.valid.table

theorem Agrees.lower (h : Agrees b mem x) : 1480 ≤ b.extent := by
  have := h.table_fit
  have := h.valid.fixed
  omega

theorem Agrees.fields (h : Agrees b mem x) (g : Geometry p b) :
    wordAt mem (b.state + 928) = x.table ∧
    wordAt mem (b.state + 936) = x.streams := by
  have := h.lower
  constructor
  · change BitVec.ofNat 64 (readLE mem (b.state + BitVec.ofNat 64 928).toNat 8) = _
    rw [h.stateRead g (by omega) (by decide)]
    rfl
  · change BitVec.ofNat 64 (readLE mem (b.state + BitVec.ofNat 64 936).toNat 8) = _
    rw [h.stateRead g (by omega) (by decide)]
    rfl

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
    change Slot.index x.handle < x.streams.toNat at valid
    have extent := h.table_fit
    have bound : b.extent ≤ 2^64 := by
      have r : b.state.toNat + b.extent ≤ 2^64 := g.state
      omega
    let off := (lookupValues x).offset
    have offNat : off.toNat = x.table.toNat + Slot.index x.handle * 352 := by
      change (BitVec.ofNat 64 (x.table.toNat + Slot.index x.handle * 352)).toNat = _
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

def lookupData (link : Resolved l c b) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (g : Geometry p b) (h : Agrees b mem x)
    (header : Address → Slot.Header) : Lookup.Data p .stream where
  b := b.lookupBuffers p
  e := lookupSite p
  w := loan b p
  l := c.lookup
  ch := c.slot
  valid := g.lookupGeo h.room
  v := inputs x header
  layout := ⟨g.stateAlign,g.state,h.valid.aligned,h.valid.fixed,rfl,h.table_fit⟩
  pc := loc.lookup.symm
  resume := (return_sites link loc caller).1
  origin := link.identities.1
  incoming := (lookup_site p).1
  call := link.identities.2.1
  slide := link.slotSlide
  callee := link.slotEntry
  nested := link.slotSite
  target := loc.slot.symm

end Quic.OnStreamWrite.Registered
