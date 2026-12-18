import Proofs.QuicSegmentAddOctet

namespace Quic.SegmentAdd.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {x : Input} {g : Gap} {q : Request}
  {node i : Nat} {orig m n r : Bytes}

def readPtr (b : Buffers) (q : Request) (g : Gap) (i : Nat) :=
  b.data + BitVec.ofNat 64 (q.source g.start) + BitVec.ofNat 64 i

def writePtr (b : Buffers) (node i : Nat) :=
  recordPtr b node + 24 + BitVec.ofNat 64 i

def part (x : Input) (g : Gap) (node : Nat) (r : Bytes) (i : Nat) : Bytes :=
  fun j => if node + 24 ≤ j ∧ j < node + 24 + i then
    x.data (x.request.source g.start + (j - (node + 24)))
  else g.headers node r j

theorem part_zero (x : Input) (g : Gap) (node : Nat) (r : Bytes) :
    part x g node r 0 = g.headers node r := by
  funext j
  unfold part
  rw [if_neg (by omega)]

theorem Space.read (room : Space b q g node) (geo : Geometry p b) (lt : i < g.length) :
    inside b.source (readPtr b q g i) 1 ∧
    (readPtr b q g i).toNat = b.data.toNat + (q.source g.start + i) := by
  have fit : q.source g.start + i + 1 ≤ b.source.size := by
    change _ ≤ b.dataSize
    have := room.input
    omega
  rw [readPtr,BitVec.add_assoc,←BitVec.ofNat_add]
  exact ⟨inside_offset geo.sourceValid fit (by decide),offset_nat geo.sourceValid fit (by decide)⟩

theorem Space.write (room : Space b q g node) (geo : Geometry p b) (lt : i < g.length) :
    inside b.arena (writePtr b node i) 1 ∧
    (writePtr b node i).toNat = b.state.toNat + (node + 24 + i) := by
  have fit : node + 24 + i + 1 ≤ b.arena.size := by
    change _ ≤ b.extent
    have := room.room
    omega
  have addr : writePtr b node i = b.state + BitVec.ofNat 64 (node + 24 + i) := by
    rw [writePtr,recordPtr,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc];rfl
  rw [addr]
  exact ⟨inside_offset geo.state fit (by decide),offset_nat geo.state fit (by decide)⟩

theorem Space.byte (room : Space b x.request g node) (geo : Geometry p b) (a : Agrees b orig x)
    (lt : i < g.length)
    (frame : ∀ v, untouched p b v → m v.toNat = orig v.toNat) :
    m (readPtr b x.request g i).toNat = x.data (x.request.source g.start+i) := by
  obtain ⟨cell,addr⟩ := room.read geo lt
  have hit := submem cell (x := readPtr b x.request g i)
    ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 1;decide)⟩
  rw [frame _ ⟨geo.data _ (by simp [Buffers.regions]) _ hit,
    geo.data _ (by simp [Buffers.regions]) _ hit,fun bad =>
      geo.data (b.stack p) (by simp [Buffers.regions]) _ hit (submem (Geometry.scratchStack p b) bad)⟩,addr]
  exact a.source _ (by have := room.input;omega)

theorem Space.put (room : Space b x.request g node) (geo : Geometry p b) (lt : i < g.length)
    (prior : Mirror b.extent (view m b.state) (part x g node r i))
    (store : n = putOctet m (writePtr b node i) (x.data (x.request.source g.start+i))) :
    Mirror b.extent (view n b.state) (part x g node r (i+1)) ∧ StackSame p b m n := by
  obtain ⟨cell,addr⟩ := room.write geo lt
  rw [store]
  constructor
  · intro j hj
    unfold view
    by_cases eq : j = node + 24 + i
    · rw [eq,←addr,putOctet.eq,part,if_pos (by omega),Nat.add_sub_cancel_left]
    · rw [putOctet.ne _ _ _ (by omega)]
      refine (prior j hj).trans ?_
      unfold part
      split <;> split <;> first | rfl | omega
  · apply stack_same geo
    intro v hv
    apply putOctet.ne
    intro eq
    apply geo.stateApart (r := b.stack p) (by simp) v _ hv
    exact submem cell (x := v) (by change (writePtr b node i).toNat ≤ v.toNat ∧ v.toNat < (writePtr b node i).toNat + 1;omega)

end Quic.SegmentAdd.Registered
