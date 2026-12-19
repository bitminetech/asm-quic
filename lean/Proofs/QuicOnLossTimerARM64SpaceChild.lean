import Proofs.QuicOnLossTimerARM64Live
import Proofs.QuicSpaceARM64
import Expected.QuicOnLossTimerARM64SpaceRun
import Proofs.QuicOnLossTimerSpaceLink
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem Loaded.bound (e : Loaded load a) : Bound load a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

variable {es : List Space.Registered.TraceEvent}
theorem pn_unique {base : Address} {u : State}
    {es fs : List Space.Registered.TraceEvent}
    (left : Rd8.ARM64.Fetched (Space.ARM64.program base) s es t)
    (right : Rd8.ARM64.Fetched (Space.ARM64.program base) s fs u)
    (len : es.length = fs.length) : t = u ∧ es = fs := by
  induction left generalizing fs u with
  | done => cases right <;> simp_all
  | next _ op _ ih =>
    cases right with
    | done => simp at len
    | next _ other tail =>
      cases Option.some.inj (op.symm.trans other)
      obtain ⟨rfl,rfl⟩ := ih tail (Nat.succ.inj len)
      exact ⟨rfl,rfl⟩

theorem space_entry (l : Load os.profile) : (spaceLoad l).actualEntry = l.actualEntry := by
  cases os <;> rfl

theorem space_link (l : Load os.profile) :
    (spaceLoad l).actualCall + 4 = continuation l := by
  cases os <;> rfl

theorem SpaceRun.raw (h : SpaceRun load s es t) : spaceRaw load.actualEntry s t := by
  rw [←space_entry]
  exact ⟨es,h.2⟩

theorem spaceRaw_unique {base : Address} {u : State} (left : spaceRaw base s t) (right : spaceRaw base s u) : t = u := by
  obtain ⟨_,a,b⟩ := left
  obtain ⟨_,c,d⟩ := right
  exact (pn_unique b d (a.trans c.symm)).1

theorem space_equal (os : OS) : Equal (Space.ARM64.registered (spaceOS os)).Requirements := by
  cases os with
  | linux => exact Space.ARM64.linux_equal
  | windows => exact Space.ARM64.windows_equal
  | macos => exact Space.ARM64.macos_equal


end Quic.OnLossTimer.ARM64
