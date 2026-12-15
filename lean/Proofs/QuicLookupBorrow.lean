import Proofs.QuicLookupChild

namespace Quic.Lookup
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Slot (TableKind)
variable {p : Profile} {k : TableKind} (d : Data p k)

def mutableAt (p : Profile) (b : Buffers) (x : Address) :=
  b.result.Contains x ∨ (b.frame p).Contains x

theorem Data.quietText {r : Region} (hr : r ∈ [d.b.code p k,d.b.callee p])
    {i : Nat} (hi : i < r.size) : ¬ mutableAt p d.b (atByte r.base i) := by
  have g := d.valid.code _ (List.mem_cons_of_mem _ hr)
  have loc := member g.1 hi
  exact fun bad => bad.elim (fun out => g.2.2.2.1 _ out loc)
    (fun stack => g.2.2.2.2.1 _ (d.frameIn.sub stack) loc)

theorem Data.quietState {x} (h : d.b.ram.Contains x) : ¬ mutableAt p d.b x :=
  fun bad => bad.elim (fun out => d.valid.writeSep.1 _ out h)
    (fun stack => d.valid.stackData.1 _ (d.frameIn.sub stack) h)

theorem Data.quietHandle (i : Nat) (hi : i < 8) :
    ¬ mutableAt p d.b (atByte d.b.handle i) := by
  have a := member (r := d.b.input) d.valid.handle hi
  exact fun bad => bad.elim (fun out => d.valid.writeSep.2.1 _ out a)
    (fun stack => d.valid.stackData.2 _ (d.frameIn.sub stack) a)

theorem Data.quietWord {a : Address} (h : Within ⟨a,8⟩ d.b.ram) (i : Nat) (hi : i < 8) :
    ¬ mutableAt p d.b (atByte a i) :=
  d.quietState (h.sub (member h.1 hi))

theorem Data.frameOffset {j i : Nat} (bound : j+i < owned p) :
    (d.b.frame p).Contains (atByte (atByte d.b.low j) i) := by
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact member d.frameIn.1 bound

theorem Data.quietOuter (i : Nat) (hi : i < p.stack) :
    ¬ mutableAt p d.b (atByte (d.b.sp p) i) := by
  have a : (d.b.stack p).Contains (atByte (d.b.sp p) i) := by
    unfold Buffers.sp atByte
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact member d.valid.stack (Nat.add_lt_add_left hi _)
  intro bad
  rcases bad with out|stack
  · exact d.valid.writeSep.2.2 _ out a
  · have endsp := disp d.valid.sp
    have v := d.valid.stack
    simp only [Region.Valid,Buffers.stack] at v
    simp only [Region.Contains,Buffers.frame,Buffers.sp] at stack
    rw [disp (by rw [endsp];omega),endsp] at stack
    omega

theorem Data.outputByte {i : Nat} (hi : i < 8) :
    d.b.result.Contains (atByte d.b.output i) :=
  member d.valid.output hi

theorem Data.selected (yes : d.v.valid) {j : Nat} (hj : j + 4 ≤ 8) (i : Nat) (hi : i < 4) :
    ¬ mutableAt p d.b (atByte (atByte (d.b.state+d.v.offset) j) i) := by
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact d.quietWord (candidateWithin d yes).1 _ (by omega)

theorem Data.sameText (m n : Address → BitVec 8)
    (h : ∀ x, ¬ mutableAt p d.b x → n x = m x)
    (loaded : Loaded d m) : Holds n d.b.entry (Linked.image p k) := by
  intro i hi
  rw [h (atByte d.b.entry i) (d.quietText (r := d.b.code p k) (by simp)
    (show i < (d.b.code p k).size by simp only [Buffers.code,Linked.text,List.length_append];omega))]
  simpa only [Linked.text,List.getElem_append_left hi] using
    loaded.caller i (by simp only [Linked.text,List.length_append];omega)

theorem Data.sameChild (m n : Address → BitVec 8)
    (h : ∀ x, ¬ mutableAt p d.b x → n x = m x)
    (loaded : Loaded d m) : Holds n d.b.target (Slot.Registered.image p) := by
  intro i hi
  rw [h (atByte d.b.target i) (d.quietText (r := d.b.callee p) (by simp) hi)]
  exact loaded.child i hi

end Quic.Lookup
