import Proofs.QuicConnTellOpenBytes

namespace Quic.ConnTell.Registered
open Quic.StreamTell (Notice)
open Quic.StreamTell.Registered (byteRun)
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (written wordAt subvalid submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

set_option maxHeartbeats 3000000

structure RecordPrefix (b : Buffers) (m t : Bytes) (count n d : Nat) (xs : List UInt8) : Prop where
  frame : Emission b m t count n
  length : xs.length = d
  bytes : byteRun t (actionRecord b count).toNat xs
  zero : ∀ i, d ≤ i → i < n → t ((actionRecord b count).toNat+i) = 0

variable {b : Buffers} {p : Profile} {m t : Bytes} {count n d : Nat}
    {v w : Address} {xs ys : List UInt8}

theorem ListReady.startRecord (data : ListReady b m count n) (g : Geometry p b) (kind : Address) :
    RecordPrefix b m (posted b m kind count n) count n 16
      (Notice.le (BitVec.ofNat 64 n) ++ Notice.le kind) := by
  refine ⟨data.emit g kind,by simp,data.header g kind,?_⟩
  intro i lo hi
  have enough := data.enough
  rw [data.position g,Nat.add_assoc,postedNat g (by omega)]
  simp only [Action.stateByte,actionCommit,Action.actionByte,Action.actionHeader]
  rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,if_neg (by omega),if_neg (by omega)]
  rfl

theorem RecordPrefix.word (h : RecordPrefix b m t count n d xs)
    (data : ListReady b m count n) (g : Geometry p b) (fit : d+8 ≤ n) (w : Address) :
    RecordPrefix b m (written t (actionRecord b count+BitVec.ofNat 64 d) w)
      count n (d+8) (xs ++ Notice.le w) := by
  have pos := data.atField g fit
  refine ⟨data.putField g fit h.frame w,by simp [h.length],h.bytes.word w (by rw [h.length,pos]),?_⟩
  intro i lo hi
  exact Eq.trans (if_neg (by dsimp only;omega) :
    written t (actionRecord b count+BitVec.ofNat 64 d) w _ = t _) (h.zero i (by omega) hi)

theorem RecordPrefix.pad (h : RecordPrefix b m t count n d xs) (k : Nat) (fit : d+k ≤ n) :
    RecordPrefix b m t count n (d+k) (xs ++ List.replicate k 0) := by
  refine ⟨h.frame,by simp [h.length],h.bytes.append ?_,fun i lo hi => h.zero i (by omega) hi⟩
  intro i hi
  rw [List.length_replicate] at hi
  rw [List.getElem_replicate,h.length,Nat.add_assoc]
  exact h.zero _ (by omega) (by omega)

theorem Emission.state (em : Emission b m t count n) (g : Geometry p b)
    (x : Address) (hit : b.state.Contains x) : t x.toNat = m x.toNat := by
  have miss : ¬ b.list.Contains x := (List.pairwise_cons.mp g.apart).1 _ (by simp) x hit
  change ¬ (b.actions.toNat ≤ x.toNat ∧ x.toNat < b.actions.toNat+b.capacity) at miss
  have := em.enough
  exact em.outside _ (by omega) (by omega)

theorem Emission.copy (em : Emission b m t count n) (g : Geometry p b)
    (data : ListReady b m count n) (r : Move) {k : Nat} (fit : d+k ≤ n)
    (pos : r.dst.toNat = (actionRecord b count).toNat + d) :
    Emission b m (copiedBytes r k t) count n := by
  rw [data.position g] at pos
  refine ⟨em.enough,?_,?_⟩
  · refine (sameWord (subvalid g.list (g.headerRead (d := 16) (by decide)))
      (v := b.actions+16) ⟨Nat.le_refl _,Nat.le_refl _⟩ ?_).trans em.used
    intro x hit
    have addr : (b.actions+16).toNat = b.actions.toNat + 16 :=
      offset_nat (subvalid g.list g.headerInside) (d := 16) (w := 8) (by dsimp;decide) (by decide)
    change (b.actions+16).toNat ≤ x.toNat ∧ x.toNat < (b.actions+16).toNat+8 at hit
    exact if_neg (by omega)
  · intro i h₁ h₂
    exact (if_neg (by omega) : copiedBytes r k t i = t i).trans (em.outside _ h₁ h₂)

theorem RecordPrefix.copy (h : RecordPrefix b m t count n d xs)
    (data : ListReady b m count n) (g : Geometry p b) (r : Move) {k : Nat}
    (room : PayloadRoom b r k) (fit : d+k ≤ n)
    (pos : r.dst.toNat = (actionRecord b count).toNat + d)
    (len : ys.length = k) (src : byteRun m r.src.toNat ys) :
    RecordPrefix b m (copiedBytes r k t) count n (d+k) (xs ++ ys) := by
  have hx := h.length
  refine ⟨h.frame.copy g data r fit pos,by simp [hx,len],h.bytes.keep (t := copiedBytes r k t) ?_
    |>.append ?_,?_⟩
  · intro i lo hi
    exact if_neg (by omega)
  · intro i hi
    have lt : i < k := by omega
    rw [hx,← pos,copiedBytes,if_pos (by omega),Nat.add_sub_cancel_left]
    have addr : (r.src + BitVec.ofNat 64 i).toNat = r.src.toNat+i :=
      offset_nat (subvalid g.state room.src) (w := 1) lt (by decide)
    have eq := h.frame.state g _ (offset_in g.state room.src lt)
    rw [addr] at eq
    exact eq.trans (src i hi)
  · intro i lo hi
    exact (if_neg (by omega) : copiedBytes r k t _ = t _).trans (h.zero i (by omega) hi)

end Quic.ConnTell.Registered
