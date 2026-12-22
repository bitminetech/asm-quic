import Proofs.QuicFinMessageARM64Restore
import Proofs.QuicFinMessageMemory

namespace Quic.FinMessage.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

abbrev spot (s : State) (i : Nat) := atByte (bottom s) i

theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.sp.toNat - 1888 :=
  minusNat s.sp 1888 e.room

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 1888 a := by
  have := e.room
  rw [stackFree,within,e.low]
  omega

theorem Entry.stack (e : Entry os base s) : Stack (bottom s) 1888 := by
  have := e.room
  have := spMod e
  constructor <;> rw [e.low] <;> omega

theorem Entry.apart (e : Entry os base s) (hp : protectedAt s a) :
    ¬within (reg s 0) 36 a ∧ ¬within (tls s+616) 32 a ∧ ¬within (bottom s) 1792 a := by
  rcases hp with h | h
  · have off := e.off.mp h.1
    exact ⟨h.2.2,h.2.1,fun w => off ⟨w.1,by have := w.2;omega⟩⟩
  · have hs : within (bottom s) 1888 a := by rw [within,e.low];have := e.room;omega
    exact ⟨fun w => e.buffers.dst.apart _ w hs,
      fun w => e.buffers.tls.apart _ (e.buffers.digest w) hs,
      by rw [within,e.low];have := e.room;omega⟩

theorem Stable.byte (h : Stable s m) (e : Entry os base s) (v : BitVec 8) (hi : i < 4) :
    Stable s (m.write8 (offset (reg s 0) i) v) := by
  refine ⟨store8 h.keep,?_⟩
  intro a ha
  have ne : a ≠ offset (reg s 0) i := by
    intro eq
    apply (e.apart ha).1
    rw [eq]
    exact inside e.buffers.dst.bound (by omega)
  simp only [Memory.write8,if_neg ne]
  exact h.frame a ha

theorem Stable.grant (h : Stable s m) (e : Entry os base s) (hi : i < 4) :
    m.canWrite (offset (reg s 0) i) 1 = true :=
  (writable h.keep _ _).trans (e.headerWrite i hi)

def marked (s : State) : Memory :=
  ((((saves s 6).write8 (reg s 0+0) 20).write8 (reg s 0+1) 0).write8
    (reg s 0+2) 0).write8 (reg s 0+3) 32

theorem markedAway (e : Entry os base s) (hs : stackFree s a) (ha : ¬within (reg s 0) 4 a) :
    (marked s).cells a = s.mem.cells a := by
  have ne : ∀ i < 4, a ≠ atByte (reg s 0) i := by
    intro i hi eq
    apply ha
    rw [eq]
    have bound : (reg s 0).toNat + 36 ≤ 2^64 := e.buffers.dst.bound
    exact inside (by omega) hi
  have h0 : a ≠ reg s 0+0 := ne 0 (by decide)
  have h1 : a ≠ reg s 0+1 := ne 1 (by decide)
  have h2 : a ≠ reg s 0+2 := ne 2 (by decide)
  have h3 : a ≠ reg s 0+3 := ne 3 (by decide)
  simp only [marked,Memory.write8,if_neg h0,if_neg h1,if_neg h2,if_neg h3]
  apply savedAway s 6 (by decide)
  rintro i hi rfl
  exact slotBusy e hi hs

theorem before (e : Entry os base s) :
    Before (bottom s) 1888 (pointers base s) s.mem.read8 (marked s).read8 := by
  constructor
  · intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;>
      simp [pointers,marked,Memory.read8,Memory.write8,atByte,header] <;> rfl
  · intro a ha hd
    simp only [Memory.read8,markedAway e (e.off.mpr ha) hd]


end Quic.FinMessage.ARM64
