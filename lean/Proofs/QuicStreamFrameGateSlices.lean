import Proofs.QuicStreamFrameGateApply

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.StreamFree.Registered (subvalid subinside submem)
open MayElicit.Resources

def Apart (v : Address) (n : Nat) (w : Address) (m : Nat) : Prop :=
  ∀ i j, i < n → j < m → v + BitVec.ofNat 64 i ≠ w + BitVec.ofNat 64 j

variable {p : Profile} {b : Buffers} {l ring : Load p} {calls : Calls p}
    {v w : Address} {n m d : Nat} {r s : Region}

theorem Apart.flip (h : Apart v n w m) : Apart w m v n :=
  fun i j hi hj => Ne.symm (h j i hj hi)

theorem Apart.disjoint (h : Apart v n w m) : (Region.mk v n).Disjoint ⟨w,m⟩ := by
  intro x left right
  simp only [Region.Contains] at left right
  apply h (x.toNat-v.toNat) (x.toNat-w.toNat) (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem apartOf (rv : r.Valid) (sv : s.Valid) (away : r.Disjoint s)
    (left : inside r v n) (right : inside s w m) : Apart v n w m := by
  intro i j hi hj eq
  have hit := offset_in rv left hi
  rw [eq] at hit
  exact away _ hit (offset_in sv right hj)

theorem includes {base : Address} (fit : n ≤ m) : inside ⟨base,m⟩ base n :=
  ⟨Nat.le_refl _,Nat.add_le_add_left fit _⟩

def dataWords (p : Profile) (b : Buffers) : List Address :=
  [b.connection + 2216,b.connection + 2200,b.connection + 2224,b.connection + 2232,
    b.packet+40,b.packet+40+8,b.request+40,localPtr p b 112]

theorem GateLoad.position (z : GateLoad l ring b) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls) :
    b.child .admission = (MayElicit.coordinates p).gate + ring.slide ∧
    ring.actualCall = b.child .admission + MayElicit.callOffset p := by
  have eq : b.child .admission = (MayElicit.coordinates p).gate + ring.slide :=
    (gateBinding linked placed bound z.target z.branch z.slide).1.entry
  have enc : (MayElicit.coordinates p).call =
      (MayElicit.coordinates p).gate + MayElicit.callOffset p := by cases p <;> decide
  exact ⟨eq,by rw [eq,ring.callIdentity,z.branch,enc,BitVec.add_assoc,BitVec.add_assoc,
    BitVec.add_comm ring.slide]⟩

namespace Geometry
variable (g : Geometry p b)

theorem lowRange : inside (b.scratch p) (b.stackBase p) 64 := by
  simp only [inside,Buffers.scratch,writable,depth]
  omega

include g

theorem lowSlot (fit : d+8 ≤ 64) : inside (b.scratch p) (b.stackBase p + BitVec.ofNat 64 d) 8 :=
  subinside lowRange (inside_offset (subvalid g.scratch lowRange) fit (by decide))

theorem lowRead (fit : d+8 ≤ 64) : reads p b (b.stackBase p + BitVec.ofNat 64 d) 8 :=
  .inr (.inr (.inr (.inr (subinside (scratchStack p b) (g.lowSlot fit)))))

theorem lowWrite (fit : d+8 ≤ 64) : writes p b (b.stackBase p + BitVec.ofNat 64 d) 8 :=
  .inr (.inr (.inr (g.lowSlot fit)))

theorem lowAligned (fit : d+8 ≤ 64) (al : d%8 = 0) :
    (b.stackBase p + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have eq : (b.stackBase p + BitVec.ofNat 64 d).toNat = (b.stackBase p).toNat+d :=
    offset_nat (subvalid g.scratch lowRange) fit (by decide)
  rw [eq]
  have := g.child_aligned
  cases p <;> simp only [Profile.stack] at * <;> omega

theorem lowBefore (fit : d+8 ≤ 64) :
    (b.stackBase p + BitVec.ofNat 64 d).toNat + 8 ≤ (b.fp p).toNat := by
  have eq : (b.stackBase p + BitVec.ofNat 64 d).toNat = (b.stackBase p).toNat+d :=
    offset_nat (subvalid g.scratch lowRange) fit (by decide)
  rw [eq,g.stack_nat,g.fp_nat]
  have := g.below
  unfold writable depth at *
  omega

theorem outWrite : writes p b (localPtr p b 120) 8 :=
  .inr (.inr (.inr (g.frameWord (off := bodyStart p+120)
    (by cases p <;> decide) (by decide))))

theorem gateApart (code : GateText p b ring) {a c : Area}
    (mutable : mutableArea a = true) (diff : a ≠ c)
    (left : inside (gateRegion p b ring a) v n)
    (right : inside (gateRegion p b ring c) w m) :
    Apart v n w m :=
  apartOf (g.gateValid code a) (g.gateValid code c) (g.gateSeparate code mutable diff) left right

theorem dataAccess (code : GateText p b ring) (hit : v ∈ dataWords p b) :
    reads p b v 8 ∧ Apart (b.stackBase p) 64 v 8 ∧ v.toNat % 8 = 0 := by
  have stack : inside (gateRegion p b ring .stack) (b.stackBase p) 64 :=
    includes (m := 64+p.stack) (Nat.le_add_right _ _)
  have conn (i : Nat) (fit : i + 8 ≤ 2240) (al : i%8 = 0) :
      let x := b.connection + BitVec.ofNat 64 i
      reads p b x 8 ∧ Apart (b.stackBase p) 64 x 8 ∧ x.toNat % 8 = 0 := by
    have valid := subvalid g.state g.connRange
    have fits := inside_offset valid fit (by decide)
    refine ⟨.inl (subinside g.connRange fits),g.gateApart code (c := .conn) rfl (by decide) stack fits,?_⟩
    have base : b.connection.toNat % 8 = 0 := g.gateAligned (ring := ring) .conn (by decide) (by decide)
    have eq : (b.connection + BitVec.ofNat 64 i).toNat = b.connection.toNat + i :=
      offset_nat valid fit (by decide)
    omega
  have packet (i : Nat) (fit : i + 8 ≤ 16) (al : i%8 = 0) :
      let x := b.packet+40 + BitVec.ofNat 64 i
      reads p b x 8 ∧ Apart (b.stackBase p) 64 x 8 ∧ x.toNat % 8 = 0 := by
    have valid := subvalid g.record g.packetRange
    have fits := inside_offset valid fit (by decide)
    refine ⟨.inr (.inr (.inr (.inl (subinside g.packetRange fits)))),
      g.gateApart code (c := .packet) rfl (by decide) stack fits,?_⟩
    have base : (b.packet+40).toNat % 8 = 0 := g.gateAligned (ring := ring) .packet (by decide) (by decide)
    have eq : (b.packet+40 + BitVec.ofNat 64 i).toNat = (b.packet+40).toNat + i :=
      offset_nat valid fit (by decide)
    omega
  simp only [dataWords,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact conn 2216 (by decide) (by decide)
  · exact conn 2200 (by decide) (by decide)
  · exact conn 2224 (by decide) (by decide)
  · exact conn 2232 (by decide) (by decide)
  · simpa using packet 0 (by decide) (by decide)
  · exact packet 8 (by decide) (by decide)
  · exact ⟨.inr (.inr (.inl g.spaceRange)),
      g.gateApart code (c := .space) rfl (by decide) stack (includes (Nat.le_refl 8)),
      g.gateAligned (ring := ring) .space (by decide) (by decide)⟩
  · exact ⟨.inr (.inr (.inr (.inr (g.localInside (off := 112) (by decide) (by decide))))),
      g.gateApart code (c := .needs) rfl (by decide) stack (includes (Nat.le_refl 8)),
      g.localAlign (off := 112) (by decide) (by decide)⟩

end Geometry

end Quic.StreamFrame.Registered
