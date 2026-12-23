import Proofs.QuicInitialInstallARM64Ops
import Proofs.QuicCopyARM64

namespace Quic.InitialInstall.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}

theorem prefixPath (e : Entry os base s) :
    Path (win os) base s (prefixLog base s.sp) (saving base s 6) :=
  (firstPair e).trans ((save2 e).trans ((save3 e).trans ((save4 e).trans
    ((save5 e).trans (save6 e)))))

structure Local (s : State) (m : Memory) : Prop where
  stable : Stable s m
  unchanged : ∀ a, stackFree s a → m.cells a = s.mem.cells a

theorem initial (e : Entry os base s) : Local s (saves s 6) := by
  have r : Retained s.mem (saves s 6) := (prefixPath e).keeps
  refine ⟨⟨r,fun _ _ => rfl⟩,?_⟩
  intro a sep
  apply savedAway s 6 (by decide)
  rintro i hi rfl
  exact slotBusy e hi sep

abbrev spot (s : State) (i : Nat) := atByte (bottom s) i

theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.sp.toNat - 2112 :=
  minusNat s.sp 2112 e.room

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 2112 a := by
  have := e.room
  rw [stackFree,within,e.low]
  omega

theorem Entry.stack (e : Entry os base s) : Stack (bottom s) 2112 := by
  have := e.room
  have := spMod e
  constructor <;> rw [e.low] <;> omega

theorem Local.code (h : Local s m) (e : Entry os base s) : HasImage (win os) base m :=
  h.stable.code e

end Quic.InitialInstall.ARM64
