import Proofs.QuicCopyARM64
import Proofs.QuicRandomARM64Back
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {z v : State} {m l : Memory} {off n k i j : Nat} {x : Address}

def cursor (s : State) (off : Nat) := offset (dst s) off

theorem dstNat (e : Entry base delta s) (fit : i < size s) :
    (offset (dst s) i).toNat = (dst s).toNat+i := offsetNat _ _ (by have := e.dstEnd;omega)

structure Span (s : State) (off n : Nat) : Prop where
  pos : 0 < n
  extent : off+n = size s
  here : (cursor s off).toNat = (dst s).toNat+off
  fit : (cursor s off).toNat + min 32 n ≤ 2^64
  src : (digestPtr s).toNat + min 32 n ≤ 2^64
  apart : Quic.Copy.Separated (cursor s off) (digestPtr s) (min 32 n)

theorem makeSpan (h : Head base s off n t) (e : Entry base delta s) (pos : 0 < n) :
    Span s off n := by
  have extent := h.extent
  have here : (cursor s off).toNat = (dst s).toNat+off := dstNat e (by omega)
  have lo := e.room
  have hi := s.sp.isLt
  have de := e.dstEnd
  have dg := digestNat e
  refine ⟨pos,extent,here,by omega,by omega,?_⟩
  intro p hd hs
  unfold Quic.Copy.Inside at hd hs
  have sep := e.dstFree p (by unfold Native.inside;omega)
  unfold free at sep;omega


theorem Span.dest (h : Span s off n) (hi : i < min 32 n) : ¬away s (offset (cursor s off) i) := by
  have := h.fit
  have := h.extent
  have := h.here
  unfold away
  rw [offsetNat _ _ (by omega)]
  omega

structure Moved (s : State) (off k : Nat) (m l : Memory) : Prop where
  copied : Quic.Copy.Copied m.read8 l.read8 (cursor s off) (digestPtr s) k
  rights : Retained m l
  frame : ∀ p, away s p → l.cells p = m.cells p

theorem Moved.stable (c : Moved s off k m l) (stable : Stable s m) : Stable s l :=
  ⟨stable.keep.trans c.rights,fun p hp hc hd => (c.frame p hd).trans (stable.frame p hp hc hd)⟩

structure Emitted (s t : State) (off n : Nat) (m : Memory) : Prop where
  stable : Stable s m
  count : m.read64 (counter s) = t.mem.read64 (counter s)+1
  kept : ∀ i < off, m.read8 (offset (dst s) i) = t.mem.read8 (offset (dst s) i)
  bytes : collect m.read8 (cursor s off) (min 32 n) =
    (block (collect s.mem.read8 (key s) 32) (t.mem.read64 (counter s))).take (min 32 n)

theorem Moved.emitted (c : Moved s off (min 32 n) m l) (e : Entry base delta s)
    (h : Span s off n) (d : Advanced s t m) (hash : HasDigest s t m) :
    Emitted s t off n l := by
  have here := h.here
  have extent := h.extent
  refine ⟨c.stable d.stable,?_,?_,?_⟩
  · refine Eq.trans ?_ d.count
    apply read64_agrees
    intro i hi
    apply c.frame
    have lim := e.keyEnd
    have ctr := counterNat e
    exact (e.keyFree (offset (counter s) i)
      (by unfold Native.inside;rw [offsetNat _ _ (by omega)];omega)).2
  · intro i hi
    have eq := dstNat e (i:=i) (by omega)
    have sep : ¬Quic.Copy.Inside (cursor s off) (min 32 n) (offset (dst s) i) := by
      unfold Quic.Copy.Inside;omega
    rw [c.copied _,if_neg sep]
    simp only [Memory.read8,d.same (offset (dst s) i) (by unfold away;omega)]
  · unfold HasDigest at hash
    rw [← hash]
    apply List.ext_getElem
    · simp [collect]
    intro i hi hj
    have small : i < min 32 n := by simpa [collect] using hi
    have fit := h.fit
    have addr : (offset (cursor s off) i).toNat = (cursor s off).toNat+i := offsetNat _ _ (by omega)
    have hit : Quic.Copy.Inside (cursor s off) (min 32 n) (offset (cursor s off) i) := by
      unfold Quic.Copy.Inside;omega
    simp only [collect,List.getElem_take,List.getElem_map,List.getElem_range]
    rw [c.copied _,if_pos hit,show (offset (cursor s off) i).toNat-(cursor s off).toNat = i by omega]
    rfl

#print axioms Moved.emitted

structure Source (s z : State) (m : Memory) : Prop where
  data : Advanced s z m
  hash : HasDigest s z m

theorem scratchNat (e : Entry base delta s) (slot : i = 192 ∨ i = 200) (byte : j < 8) :
    (offset (buf s) i + BitVec.ofNat 64 j).toNat = s.sp.toNat-208+i+j := by
  have lo := e.room
  have eq := bufNat e
  rw [show offset (buf s) i + BitVec.ofNat 64 j = offset (buf s) (i+j) from plus _ _ _,
    offsetNat _ _ (by omega),eq];omega

theorem Source.save (h : Source s z m) (e : Entry base delta s) (slot : i = 192 ∨ i = 200)
    (x : Address) : Source s z (m.write64 (offset (buf s) i) x) := by
  have lo := e.room
  refine ⟨h.data.keep e (store64 (keep _)) ?_,?_⟩
  · intro p hp
    apply write64_outside
    intro j hj eq
    rw [eq] at hp
    unfold protectedAt free at hp
    rw [scratchNat e slot hj] at hp;omega
  · refine Eq.trans ?_ h.hash
    apply List.map_congr_left
    intro j hj
    have bound := List.mem_range.mp hj
    have num := digestNat e
    have eq : (m.write64 (offset (buf s) i) x).cells (offset (digestPtr s) j) = m.cells (offset (digestPtr s) j) := by
      apply write64_outside
      intro k hk same
      have dg := offsetNat (digestPtr s) j (by omega)
      rw [same,scratchNat e slot hk] at dg;omega
    simp only [Memory.read8,eq]

end Quic.Random.ARM64
