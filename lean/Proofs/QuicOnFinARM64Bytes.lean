import Proofs.QuicOnFinARM64Restore
import Proofs.QuicOnFinMemory
import Proofs.QuicOnFinRestore

namespace Quic.OnFin.ARM64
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

theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.sp.toNat - 1968 :=
  minusNat s.sp 1968 e.room

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 1968 a := by
  have := e.room
  rw [stackFree,within,e.low]
  omega

theorem Entry.stack (e : Entry os base s) : Stack (bottom s) 1968 := by
  have := e.room
  have := spMod e
  constructor <;> rw [e.low] <;> omega

def work (s : State) := s.sp-176

theorem Entry.apart (e : Entry os base s) (hp : protectedAt s a) :
    ¬within (tls s+616) 32 a ∧ ¬within (bottom s) 1872 a := by
  rcases hp with h | h
  · have off := e.off.mp h.1
    exact ⟨h.2,fun w => off ⟨w.1,by have := w.2;omega⟩⟩
  · have hs : within (bottom s) 1968 a := by rw [within,e.low];have := e.room;omega
    exact ⟨fun w => e.buffers.tls.apart _ (e.buffers.digest w) hs,
      by rw [within,e.low];have := e.room;omega⟩

theorem offSaves (e : Entry os base s) (hs : stackFree s a) :
    (saves s 6).cells a = s.mem.cells a := by
  apply savedAway s 6 (by decide)
  rintro i hi rfl
  exact slotBusy e hi hs

theorem before (e : Entry os base s) :
    Quic.FinishedMac.Outside (bottom s) 1968 s.mem.read8 (saves s 6).read8 := by
  intro a ha
  have h := offSaves e (e.off.mpr ha)
  simp only [Memory.read8,h]

theorem workNat (e : Entry os base s) : (work s).toNat = s.sp.toNat-176 :=
  minusNat s.sp 176 (by have := e.room;omega)

theorem workAlign (e : Entry os base s) (sp : t.sp = work s) : t.spAligned = true := by
  apply aligned
  rw [sp,workNat e]
  have := e.room
  have := spMod e
  omega

theorem workAddr (s : State) (i : Nat) : offset (work s) i = spot s (1792+i) := by
  change atByte (work s) i = atByte (bottom s) (1792+i)
  rw [← plus]
  have h : atByte (bottom s) 1792 = work s := by
    change s.sp-1968+1792 = s.sp-176
    bv_omega
  rw [h]

theorem workSpace (e : Entry os base s) : Quic.ExpandLabel.Span (bottom s) 1792 (work s) 32 := by
  have := e.room
  constructor
  · rw [workNat e];omega
  · intro a ha
    rw [within,workNat e] at ha
    rw [within,e.low];omega

theorem workSub (e : Entry os base s) (a : Address) (ha : within (work s) 32 a) :
    within (bottom s) 1968 a := by
  rw [within,workNat e] at ha
  rw [within,e.low]
  have := e.room
  omega

theorem grantR (h : Retained s.mem m) (e : Entry os base s) (hi : i+j ≤ 80) :
    m.canRead (offset (work s) i) j = true := by
  rw [workAddr]
  exact h.readable _ _ (e.stackRead _ _ (by omega))

theorem grantW (h : Retained s.mem m) (e : Entry os base s) (hi : i+j ≤ 80) :
    m.canWrite (offset (work s) i) j = true := by
  rw [workAddr]
  exact (writable h _ _).trans (e.stackWrite _ _ (by omega))

end Quic.OnFin.ARM64
