import Proofs.QuicOnStreamResetGeometry
import Expected.QuicHeapAllocContract

namespace Quic.OnStreamReset
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.HeapAlloc.Registered (inside)
variable {p : Profile} {c : Data p}

theorem stackPart {p : Profile} : p.stack ≤ 8 := by cases p <;> decide

namespace Loans
variable (h : Loans c)
include h

theorem stackOk : c.stack.Valid := Nat.le_of_lt h.stack

theorem frameIn : Within c.frame c.stack := by
  have ht := h.stack
  simp only [Data.frame,Data.stack,Within,Region.Valid] at *
  omega

theorem childIn : Within (c.d.b.stack p) c.frame := by
  refine ⟨c.d.valid.stack,Nat.le_refl _,?_⟩
  simp only [Data.frame,Lookup.Buffers.stack]
  omega

theorem privateIn : Within (c.d.b.frame p) c.frame := by
  have a := h.childIn
  have b := c.d.frameIn
  unfold Within at *
  exact ⟨b.1,Nat.le_trans a.2.1 b.2.1,Nat.le_trans b.2.2 a.2.2⟩

theorem baseNat : c.base.toNat = c.d.b.low.toNat + (c.d.b.stack p).size := by
  have ht := h.stack
  simp only [Data.stack] at ht
  exact disp (by omega)

theorem localFit {i n : Nat} (hi : i+n ≤ ownSize p-p.stack) :
    inside c.frame (atByte c.base i) n := by
  have ht := h.stack
  have base := h.baseNat
  simp only [Data.stack] at ht
  unfold inside
  simp only [Data.frame]
  rw [disp (by omega)]
  omega

theorem localByte {i j : Nat} (hi : i + j < ownSize p-p.stack) :
    c.frame.Contains (atByte (atByte c.base i) j) := by
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have q := h.localFit (i := i+j) (n := 1) (by omega)
  exact ⟨q.1,q.2⟩

theorem localRead {i n : Nat} (hi : i+n ≤ ownSize p) :
    inside c.stack (atByte c.base i) n := by
  have ht := h.stack
  have base := h.baseNat
  simp only [Data.stack] at ht
  unfold inside
  simp only [Data.stack]
  rw [disp (by omega)]
  omega

theorem outputIn : Within c.d.b.result c.frame := by
  let i := if p = .linuxArm ∨ p = .windowsArm ∨ p = .macosArm then 16 else 0
  have size : i+8 ≤ ownSize p-p.stack := by cases p <;> decide
  refine ⟨c.d.valid.output,?_⟩
  simp only [Lookup.Buffers.result,h.out]
  exact h.localFit size

theorem inEvent : Within c.d.b.input c.input := by
  have extent := h.event
  have room := c.room
  simp only [Within,Region.Valid,Lookup.Buffers.input,Data.input,c.handle] at extent ⊢
  have j : (c.event+16).toNat = c.event.toNat + 16 := disp (n := 16) (by omega)
  omega

theorem noText {r : Region} (mem : r ∈ c.texts) {x} (hit : r.Contains x) :
    ¬ c.writable x := by
  have text := h.text r mem
  rintro (f | addr)
  · exact text.2.1 _ (h.frameIn.sub f) hit
  · apply addr
    have aux {s : Region} (hs : s ∈ c.areas) : ¬ s.Contains x :=
      fun bad => (h.borrowed s hs).2.2.2.1 r mem _ bad hit
    exact ⟨aux (by simp [Data.areas]),fun bad => text.2.2.2.1 _ bad hit,
      aux (by simp [Data.areas]),aux (.tail _ (.tail _ (.head _)))⟩

theorem cleanRAM {x} (hit : c.d.b.ram.Contains x) : ¬ c.frame.Contains x :=
  fun bad => h.data.2 x (h.frameIn.sub bad) hit

theorem cleanHandle (i : Nat) (hi : i < 8) : ¬ c.frame.Contains (atByte c.d.b.handle i) :=
  fun bad => h.data.1 _ (h.frameIn.sub bad) (h.inEvent.sub (member c.d.valid.handle hi))

theorem quietWord {a : Address} (inside : Within ⟨a,8⟩ c.d.b.ram) (i : Nat) (hi : i < 8) :
    ¬ c.frame.Contains (atByte a i) :=
  h.cleanRAM (inside.sub (member inside.1 hi))

theorem selected (valid : c.d.v.valid) {j : Nat} (bound : j+4 ≤ 8) (i : Nat) (hi : i < 4) :
    ¬ c.frame.Contains (atByte (atByte (c.d.b.state+c.d.v.offset) j) i) := by
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.quietWord (Lookup.candidateWithin c.d valid).1 _ (by omega)

theorem loaded {m n : Address → BitVec 8} (resident : Loaded c m)
    (unchanged : ∀ a, ¬ c.writable a → n a = m a) : Loaded c n := by
  have same {r : Region} (mem : r ∈ c.texts) {bs : List UInt8}
      (size : bs.length = r.size) (bytes : Holds m r.base bs) : Holds n r.base bs := by
    intro i hi
    rw [unchanged _ (h.noText mem (member (h.text r mem).1 (size ▸ hi)))]
    exact bytes i hi
  exact ⟨same (r := c.incoming) (by simp [Data.texts]) rfl resident.source,
    same (r := c.code) (by simp [Data.texts]) rfl resident.code,
    same (r := c.d.b.code p .stream) (by simp [Data.texts]) rfl resident.child,
    same (r := c.d.b.callee p) (by simp [Data.texts]) rfl resident.slot⟩

end Loans
end Quic.OnStreamReset
