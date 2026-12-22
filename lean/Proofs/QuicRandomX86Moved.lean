import Proofs.QuicCopyX86_64
import Proofs.QuicRandomX86Select
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

structure Span (s : Cpu) (off n : Nat) : Prop where
  pos : 0 < n
  extent : off+n = size s
  here : (cursor s off).toNat = (dst s).toNat+off
  fit : (cursor s off).toNat + min 32 n ≤ 2^64
  src : (digestPtr s).toNat + min 32 n ≤ 2^64
  apart : Quic.Copy.Separated (cursor s off) (digestPtr s) (min 32 n)

theorem digestNat (e : Entry win base s) :
    (digestPtr s).toNat = s.regs.rsp.toNat-104 := slotNat e (n:=13) (by decide)

theorem makeSpan (h : Head base s off n t) (e : Entry win base s) (pos : 0 < n) :
    Span s off n := by
  have extent := h.extent
  have here : (cursor s off).toNat = (dst s).toNat+off := dstNat e (by omega)
  have lo := e.stackLower
  have hi := e.stackUpper
  have de := e.dstEnd
  have dg := digestNat e
  refine ⟨pos,extent,here,by omega,by omega,?_⟩
  intro p hd hs
  unfold Quic.Copy.Inside at hd hs
  have sep := (e.dstSeparate p (by unfold Native.inside;omega)).1
  unfold stackFree outside at sep;omega

def Moved (s : Cpu) (off k : Nat) (m l : Mem) :=
  Quic.Copy.Copied m.read l.read (cursor s off) (digestPtr s) k

theorem Span.hit (h : Span s off n) (bound : k ≤ min 32 n)
    (inside : Quic.Copy.Inside (cursor s off) k p) : ¬dstFree s p := by
  have := h.here
  have := h.extent
  unfold Quic.Copy.Inside at inside
  unfold dstFree outside;omega

theorem Moved.away (c : Moved s off k m l) (h : Span s off n)
    (bound : k ≤ min 32 n) (away : dstFree s p) : l.read p = m.read p :=
  (c p).trans (if_neg fun hit => h.hit bound hit away)

theorem Moved.stable (c : Moved s off k m l) (h : Span s off n)
    (bound : k ≤ min 32 n) (stable : Stable s m) : Stable s l := by
  intro p sp ha hd
  rw [c.away h bound hd,stable p sp ha hd]

structure Emitted (s t : Cpu) (off n : Nat) (m : Mem) : Prop where
  stable : Stable s m
  count : m.readSize .q (counter s) = t.mem.readSize .q (counter s)+1
  kept : ∀ i < off, m.read (offset (dst s) i) = t.mem.read (offset (dst s) i)
  bytes : collect m.read (cursor s off) (min 32 n) =
    (block (collect s.mem.read (key s) 32) (t.mem.readSize .q (counter s))).take (min 32 n)

theorem Moved.emitted (c : Moved s off (min 32 n) m l) (e : Entry win base s)
    (h : Span s off n) (d : Advanced s t m) (hash : HasDigest s t m) :
    Emitted s t off n l := by
  have here := h.here
  have extent := h.extent
  refine ⟨c.stable h (Nat.le_refl _) d.stable,?_,?_,?_⟩
  · refine Eq.trans ?_ d.count
    apply read_word_unchanged
    intro i hi
    apply c.away h (Nat.le_refl _)
    have lim := e.keyEnd
    have ctr := ctrNat e
    exact (e.separate _ (by unfold Native.inside;rw [offset_nat _ _ (by omega)];omega)).2.1
  · intro i hi
    have eq := dstNat e (i:=i) (by omega)
    have away : ¬Quic.Copy.Inside (cursor s off) (min 32 n) (offset (dst s) i) := by
      unfold Quic.Copy.Inside;omega
    rw [c _,if_neg away,d.same _ (by unfold dstFree outside;omega)]
  · unfold HasDigest at hash
    rw [← hash]
    apply List.ext_getElem
    · simp [collect]
    intro i hi hj
    have small : i < min 32 n := by simpa [collect] using hi
    have fit := h.fit
    have addr : (offset (cursor s off) i).toNat = (cursor s off).toNat+i := offset_nat _ _ (by omega)
    have hit : Quic.Copy.Inside (cursor s off) (min 32 n) (offset (cursor s off) i) := by
      unfold Quic.Copy.Inside;omega
    simp only [collect,List.getElem_take,List.getElem_map,List.getElem_range]
    rw [c _,if_pos hit,show (offset (cursor s off) i).toNat-(cursor s off).toNat = i by omega]
    rfl

#print axioms Moved.emitted
end Quic.Random.X86_64
