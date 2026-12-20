import Proofs.QuicAppFramesLoans

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.StreamRead (address)

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {prior now : Word}
    {header payload : Nat → Prop} {job : Stream} {s : State} {calls : Calls p} {layout : WriterMap p}
    {x : Slot} {xs : List Slot} {slots : List (Nat × Address)}

/-- Two word readers agree on the 352-byte stream record. -/
def SlotWords (a : Address) (before after : Word) :=
  ∀ d : Nat, d+8 ≤ 352 → after (a+BitVec.ofNat 64 d) = before (a+BitVec.ofNat 64 d)

variable {v : Address} {ls : StreamOut.Losses}

theorem SlotWords.loss (eq : SlotWords v prior now) (image : LossImage v prior ls) :
    LossImage v now ls := by
  constructor
  · erw [eq 128 (by decide)];exact image.count
  · intro i hi
    rw [rangeAt,address,eq (136+16*i) (by omega)]
    exact image.first i hi
  · intro i hi
    have same : now (rangeAt v i + 8) = prior (rangeAt v i + 8) := by
      rw [rangeAt,address,BitVec.add_assoc,show (8 : Address) = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
      exact eq _ (by omega)
    rw [same];exact image.stop i hi

theorem SlotWords.assigned (eq : SlotWords v prior now) {src : StreamOut.Source} {flags : UInt64}
    (image : Assigned v prior src flags ls) : Assigned v now src flags ls := by
  have base : now v = prior v := by simpa using eq 0 (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,eq.loss image.lost,?_⟩
  · rw [base];exact image.generation
  · erw [eq 32 (by decide)];exact image.id
  · erw [eq 48 (by decide)];exact image.streamFlags
  · erw [eq 64 (by decide)];exact image.code
  · erw [eq 72 (by decide)];exact image.head
  · erw [eq 88 (by decide)];exact image.base
  · erw [eq 96 (by decide)];exact image.written
  · erw [eq 104 (by decide)];exact image.sent
  · erw [eq 120 (by decide)];exact image.tx
  · erw [eq 336 (by decide)];exact image.rx

theorem SlotWords.updated (eq : SlotWords v prior now) {delta : Update}
    (image : Updated v prior delta) : Updated v now delta := by
  refine ⟨?_,?_,eq.loss image.losses⟩
  · erw [eq 48 (by decide)];exact image.flags
  · erw [eq 104 (by decide)];exact image.sent

theorem chainWords (chain : Chain b prior xs)
    (same : ∀ y ∈ xs, SlotWords (b.stream y.index) prior now) : Chain b now xs := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    have eq := same y List.mem_cons_self
    obtain ⟨link,field,rest⟩ := chain
    refine ⟨(eq 24 (by decide)).trans link,?_,ih rest (fun z hz => same _ (List.mem_cons_of_mem _ hz))⟩
    cases y with
    | unassigned i => exact (eq 32 (by decide)).trans field
    | assigned src flags ls => exact eq.assigned field

theorem Geometry.slotWords (g : Geometry p b) (hx : x ∈ b.slots)
    (old : Views prior orig) (current : Views now m)
    (same : ∀ v, (b.slot x.index).Contains v → m v.toNat = orig v.toNat) :
    SlotWords (b.stream x.index) prior now := by
  intro d fit
  have valid : (b.stream x.index + BitVec.ofNat 64 d).toNat+8 ≤ 2^64 :=
    subvalid g.state (g.streamRead hx fit)
  rw [old _ valid,current _ valid]
  exact sameWord (g.slot hx) (inside_offset (g.slot hx) fit (by decide)) same

theorem Geometry.otherSlot (g : Geometry p b) {y : Slot} (hx : x ∈ b.slots) (hy : y ∈ b.slots)
    (ne : x.index ≠ y.index) : (b.slot x.index).Disjoint (b.slot y.index) := by
  intro v hit other
  have diff : x.index.toNat ≠ y.index.toNat := by
    intro e;apply ne;exact UInt32.toNat_inj.mp e
  simp only [Buffers.slot,Region.Contains,g.streamNat hx,g.streamNat hy,Buffers.streamOffset] at hit other
  omega

theorem Geometry.startWord (g : Geometry p b) : inside b.state b.arena 8 := by
  have := g.conn
  have := g.tableEnd
  exact includes (by change 8 ≤ b.q.arena;omega)

def DataKeep (p : Profile) (b : Buffers) (orig m : Bytes) :=
  ∀ v : Address, untouched p b v → m v.toNat = orig v.toNat

structure DataView (p : Profile) (b : Buffers) (orig m : Bytes) (s : State) (xs : List Slot) : Prop where
  within : Within (readRequest b orig) b.sent s
  keep : DataKeep p b orig m
  gate : GateValues b m s.gate
  size : (wordAt m b.arena).toNat = b.q.arena
  table : (wordAt m (tablePtr b)).toNat = b.table
  flags : wordAt m (b.connection+72) = s.flags.toBitVec
  retirement : wordAt m (b.connection+224) = retireWord b.q s.pending
  limit : (wordAt m (b.connection+2112)).toNat = b.q.connMax
  charged : (wordAt m (b.connection+2120)).toNat = s.connSent
  chain : Chain b (wordAt m) xs
  changed : ∀ i delta, s.changed i = some delta →
    (∃ y ∈ b.slots, y.index = i) ∧ Updated (b.stream i) (wordAt m) delta
  packet : PacketView b m s.packet
  wire : WireView b m s.wire
  leading : Leading b orig m

end Quic.AppFrames.Registered
