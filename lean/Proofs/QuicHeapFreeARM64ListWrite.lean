import Proofs.QuicHeapFreeARM64Unlink

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap headField)
open Quic.HeapAlloc.ARM64 (putReg putReg_same putReg_other)

def writeEvent (p : Buffers) (site offset width : Nat) : Event :=
  ⟨pcAt p.entry site, 4, [(.write, ptr p offset, width)]⟩

theorem neighbor_store {p : Buffers} {s : State} {site start offset value : Nat}
    (scope : RAM p s.mem) (live : s.status = .Running) (pc : s.pc = pcAt p.entry site)
    (base : reg s 8 = ptr p start)
    (sites : (site = 32 ∧ reg s 2 = BitVec.ofNat 64 offset ∧ reg s 1 = BitVec.ofNat 64 value) ∨
             (site = 38 ∧ reg s 1 = BitVec.ofNat 64 offset ∧ reg s 2 = BitVec.ofNat 64 value))
    (fit : start + offset + (if site = 32 then 8 else 16) + 8 ≤ p.extent)
    (word : value < 2^64) :
    let d := start + offset + (if site = 32 then 8 else 16)
    ∃ t, Steps p.entry [plain p site, writeEvent p (site+1) d 8] s t ∧
      t.pc = pcAt p.entry (site+2) ∧ RAM p t.mem ∧
      bytes t.mem = absoluteWrites p [⟨d, 8, value⟩] (bytes s.mem) ∧
      (∀ r, r ≠ 3#5 → reg t r = reg s r) ∧ Preserved s t := by
  dsimp only
  let d := start + offset + (if site = 32 then 8 else 16)
  let u := (putReg s 3 (ptr p (start + offset))).advancePC
  have pcU : u.pc = pcAt p.entry (site+1) := pc_put pc 3 _
  have r3 : reg u 3 = ptr p (start + offset) := putReg_same s 3 _ (by decide)
  have other (r : BitVec 5) (ne : r ≠ 3#5) : reg u r = reg s r :=
    putReg_other s 3 r _ ne
  have a : run p.entry site s = u := by
    rcases sites with ⟨rfl, address, _⟩ | ⟨rfl, address, _⟩
    · rw [effect32, base, address, ptr_add]
    · rw [effect38, base, address, ptr_add]
  have pos : site < words.length ∧ site+1 < words.length := by
    rcases sites with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide
  have observe_first : observe p.entry site s = plain p site := by
    rcases sites with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> rfl
  have store : run p.entry (site+1) u =
      (u.setMem (u.mem.write64 (ptr p d) (BitVec.ofNat 64 value))).advancePC := by
    have allow : u.mem.canWrite (ptr p d) 8 = true := scope.write_state fit (by decide)
    rcases sites with ⟨rfl, _, source⟩ | ⟨rfl, _, source⟩
    · have addr : reg u 3 + 8 = ptr p d := (congrArg (· + (8 : Word)) r3).trans
        (ptr_add p (start+offset) 8)
      rw [effect33 _ _ (addr ▸ allow), addr, other _ (by decide), source]
    · have addr : reg u 3 + 16 = ptr p d := (congrArg (· + (16 : Word)) r3).trans
        (ptr_add p (start+offset) 16)
      rw [effect39 _ _ (addr ▸ allow), addr, other _ (by decide), source]
  have obs : observe p.entry (site+1) u = writeEvent p (site+1) d 8 := by
    rcases sites with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · change (⟨pcAt p.entry 33, 4, [(.write, reg u 3 + 8, 8)]⟩ : Event) = _
      rw [r3, show ptr p (start+offset) + (8 : Word) = ptr p d from ptr_add p (start+offset) 8]
      rfl
    · change (⟨pcAt p.entry 39, 4, [(.write, reg u 3 + 16, 8)]⟩ : Event) = _
      rw [r3, show ptr p (start+offset) + (16 : Word) = ptr p d from ptr_add p (start+offset) 16]
      rfl
  have first := observe_first ▸ one ⟨site, pos.1⟩ scope.image live pc a
  have last := advance_store64 (s := u) (i := ⟨site+1, pos.2⟩) scope live pcU fit word store obs
  exact ⟨_, steps_append first last.1, by simpa [Nat.add_assoc] using last.2.1,
    last.2.2.1, last.2.2.2.1, other,
    ((Preserved.put s 3 _ (by decide)).trans (Preserved.advance _)).trans last.2.2.2.2⟩

theorem head_address (p : Buffers) (order : Nat) :
    ptr p 968 + (BitVec.ofNat 64 order <<< 3) = ptr p (headField order) := by
  have scale : BitVec.ofNat 64 order <<< 3 = BitVec.ofNat 64 (order * 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod]
  rw [scale, ptr_add]
  rfl

end Quic.HeapFree.ARM64
