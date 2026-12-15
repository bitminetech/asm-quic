import Proofs.QuicHeapAllocX86Invariant
import Proofs.QuicStreamAckedX86Reset
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

theorem arena_store (p : Buffers) (m : Mem) (valid : p.ram.Valid)
    {off : Nat} (fit : off + 8 ≤ p.extent) (value : Nat) :
    stateBytes (bytes (m.writeSize .q (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value))) p =
      (Write.mk off 8 value).apply (stateBytes (bytes m) p) := by
  let q : Quic.HeapAlloc.Registered.Buffers := ⟨0,p.state,0,0,0,0,p.extent⟩
  have nat : (p.state + BitVec.ofNat 64 off).toNat = p.state.toNat + off :=
    offset_nat valid fit (by decide : 0 < 8)
  have endFit : (p.state + BitVec.ofNat 64 off).toNat+8 ≤ 2^64 := by
    change p.state.toNat+p.extent ≤ 2^64 at valid
    omega
  have formula := Quic.HeapAlloc.X86_64.writeWord m _ value endFit
  rw [nat] at formula
  change stateBytes (Quic.HeapAlloc.X86_64.bytes _) p = _
  rw [formula]
  exact Quic.HeapAlloc.Registered.relocate_writes (bytes m) q [⟨off,8,value⟩]


def durable (i : Nat) := i + 8 ≤ 80 ∧ (i + 8 ≤ 0 ∨ 24 ≤ i)

theorem Saved.transport {m u : Mem} {v : Address} (h : Saved p s v m)
    (keep : ∀ i, durable i → u.readSize .q (slot p i) = m.readSize .q (slot p i)) : Saved p s v u := by
  constructor
  · constructor
    · exact (keep 64 ⟨by decide,by decide⟩).trans h.savedrbx
    · exact (keep 56 ⟨by decide,by decide⟩).trans h.savedrbp
    · exact (keep 48 ⟨by decide,by decide⟩).trans h.savedr12
    · exact (keep 40 ⟨by decide,by decide⟩).trans h.savedr13
    · exact (keep 72 ⟨by decide,by decide⟩).trans h.link
  · exact (keep 24 ⟨by decide,by decide⟩).trans h.offset
  · exact (keep 32 ⟨by decide,by decide⟩).trans h.state

theorem Saved.stateWrite {m u : Mem} {v : Address} (h : Saved p s v m)
    (g : Geometry os.profile p) (w : MemoryFrame p.ram.Contains m u) :
    Saved p s v u := by
  apply h.transport
  intro i fit
  apply w.read64
  intro j hj hit
  apply g.stateApart _ hit
  apply offset_in g.stackValid _ hj
  have space := g.space
  rw [show slot p i = p.frameBase os.profile + BitVec.ofNat 64 i by rw [frame_base]; rfl]
  have hi := g.stack_hi
  have stack : os.profile.stack = 8 := by cases os <;> rfl
  have f := fit.1
  have low : 72 ≤ p.sp.toNat := by unfold totalSize at space; rw [own_size] at space; omega
  have addr : (p.frameBase os.profile + BitVec.ofNat 64 i).toNat =
      p.sp.toNat - 72 + i := by
    rw [BitVec.toNat_add,g.frame_nat,own_size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold Quic.HeapAlloc.Registered.inside
  have total : 72 ≤ totalSize os.profile := by unfold totalSize; rw [own_size]; omega
  change (p.stackWrite os.profile).base.toNat ≤ _ ∧
    _ ≤ (p.stackWrite os.profile).base.toNat + (totalSize os.profile + os.profile.stack)
  rw [addr,g.stack_nat,stack]
  omega

theorem write_field (e : Loaded l a) (m : Mem) (d : Nat) (fit : d + 8 ≤ 352)
    (v : Address) :
    let p := buffers a
    let u := m.writeSize .q (streamPtr a + BitVec.ofNat 64 d) v
    MemoryFrame p.ram.Contains m u ∧
      stateBytes (bytes u) p =
        (Write.mk ((input a).stream+d) 8 v.toNat).apply (stateBytes (bytes m) p) := by
  have space := stream_scope e d 8 fit (by decide)
  have bound : (input a).stream+d+8 ≤ (buffers a).extent := by have := slot_fit a; omega
  constructor
  · exact MemoryFrame.word _ _ _ fun _ hi => offset_in e.geometry.stateValid space hi
  · dsimp only
    rw [streamAddr]
    have result := arena_store (buffers a) m e.geometry.stateValid bound v.toNat
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at result
    exact result

theorem header_after_flag (m : Bytes) (s : Nat) (v : Address) :
    readWord ((Write.mk (s+48) 8 v.toNat).apply m) (s+200) = readWord m (s+200) := by
  apply read_same
  intro i ge _
  unfold Write.apply
  dsimp only
  rw [if_neg (by omega)]

end Quic.StreamAcked.X86_64
