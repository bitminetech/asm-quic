import Expected.QuicDropSpaceRecordsARM64Baseline
import Proofs.QuicDropSpaceRecordsMemory
import Proofs.QuicDropSpaceRecordsARM64Frame

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.ARM64 (stableImage write64_canRead write64_canWrite write64_readOutside)
variable {os : OS}

theorem armStack (b : Buffers) (os : OS) : b.stack os.profile = stack b := by
  cases os <;> rfl

theorem Call.stackEq (c : Call os) : c.l.stack = stack c.a.b :=
  c.valid.stack.trans (armStack _ _)

theorem Call.fs (c : Call os) : (stack c.a.b).Valid := c.stackEq ▸ c.valid.layout.stackValid

theorem Call.fi (c : Call os) : c.a.b.input.Valid := c.valid.input ▸ c.valid.layout.inputValid

theorem Call.noAlias (c : Call os) : c.a.b.ram.Disjoint (stack c.a.b) := by
  rw [← c.valid.state,← c.stackEq]
  exact c.valid.layout.stackSeparate

theorem Call.reqSeparate (c : Call os) : c.a.b.input.Disjoint (stack c.a.b) := by
  rw [← c.valid.input,← c.stackEq]
  exact c.valid.layout.inputSeparate

theorem Call.alignedFP (c : Call os) : (fp c.a.b).toNat % 16 = 0 := by
  have := c.aligned
  rw [fp,BitVec.toNat_sub]
  change ((2^64-112+c.a.b.sp.toNat)%2^64)%16 = 0
  omega

theorem Call.stackFits (c : Call os) {j : Nat} (hj : j+8 ≤ 112) :
    Fits (stack c.a.b) (fp c.a.b + w j) 8 := fits c.fs hj (by decide)

theorem Call.fitsRAM (c : Call os) {j : Nat} (hj : j+8 ≤ c.a.b.extent) :
    Fits c.a.b.ram (offset c.a.b.state j) 8 := fits c.valid.ext hj (by decide)

theorem Call.fitsConn (c : Call os) {j : Nat} (hj : j+8 ≤ 2520) :
    Fits c.a.b.ram (conn c.a.b c.a.q + w j) 8 := by
  rw [conn,Registered.add]
  exact c.fitsRAM (by have := c.valid.room;omega)

def Mutable (b : Buffers) (x : Word) := Fits b.ram x 8 ∨ Fits (stack b) x 8

def Text (b : Buffers) (r : Region) :=
  r ∈ [caller b,lookupText b,spaceText b,tidyText b]

theorem Call.textApart (c : Call os) {x : Word} (ok : Mutable c.a.b x)
    (r : Region) (mem : Text c.a.b r) : Apart r.base r.size x 8 := by
  obtain ⟨v,d,e,_⟩ := c.protectedText _ mem
  have full : Fits r r.base r.size := ⟨Nat.le_refl _, Nat.le_refl _⟩
  exact ok.elim (separate v c.valid.ext d full) (separate v c.fs e full)

theorem Permits.write (c : Call os) {x : Word} {m : Memory} (a : Permits c.a.b m)
    (ok : Mutable c.a.b x) (v : Word) : Permits c.a.b (m.write64 x v) where
  image := stableImage a.image (c.textApart ok (caller _) (by simp [Text]))
  record := stableImage a.record (c.textApart ok (lookupText _) (by simp [Text]))
  space := stableImage a.space (c.textApart ok (spaceText _) (by simp [Text]))
  tidy := stableImage a.tidy (c.textApart ok (tidyText _) (by simp [Text]))
  stateRead y h := write64_canRead _ _ _ _ _ (a.stateRead y h)
  requestRead y h := write64_canRead _ _ _ _ _ (a.requestRead y h)
  stackRead y h := write64_canRead _ _ _ _ _ (a.stackRead y h)
  stateWrite y h := by rw [write64_canWrite]; exact a.stateWrite y h
  stackWrite y h := by rw [write64_canWrite]; exact a.stackWrite y h

theorem outside64 (m : Memory) (p a x : Word)
    (outside : ∀ i < 8, a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p x).cells a = m.cells a := by
  have h0 : a ≠ p := by simpa [w] using outside 0 (by decide)
  have h1 := outside 1 (by decide)
  have h2 := outside 2 (by decide)
  have h3 := outside 3 (by decide)
  have h4 := outside 4 (by decide)
  have h5 := outside 5 (by decide)
  have h6 := outside 6 (by decide)
  have h7 := outside 7 (by decide)
  simp [Memory.write64,Memory.write8,h0,h1,h2,h3,h4,h5,h6,h7]

theorem Unchanged.write (c : Call os) {x : Word} {m : Memory}
    (a : Unchanged c.a.b c.s.mem m) (ok : Mutable c.a.b x) (v : Word) :
    Unchanged c.a.b c.s.mem (m.write64 x v) := by
  intro y ram stk
  refine (outside64 _ _ _ _ ?_).trans (a y ram stk)
  intro i hi eq
  subst y
  exact ok.elim (fun h => ram (h.atByte c.valid.ext i hi)) (fun h => stk (h.atByte c.fs i hi))

end Quic.DropSpaceRecords.ARM64
