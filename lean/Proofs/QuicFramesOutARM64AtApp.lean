import Expected.QuicFramesOutARM64AppCall
import Proofs.QuicFramesOutARM64AppUnique
import Proofs.QuicFramesOutARM64Launch
import Proofs.QuicFramesOutAppPermissions
import Proofs.QuicFramesOutAppEffect
import Proofs.QuicFramesOutAppInput

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap os.profile}

structure AtApp (a : Invocation os) (m : Bytes) (q : Quic.FramesOut.State) (s : Arm64.State) : Prop
    extends Launched a m (appSlots os.profile a.b q (dataSlots a)) .application s where
  arena : reg s 0 = a.b.arena
  request : reg s 1 = scratchAt os.profile a.b 0
  packet : reg s 2 = a.b.packet
  output : reg s 3 = appOutput a.b q.app.wire.length
  report : reg s 4 = scratchAt os.profile a.b 32
  data : DataView os.profile a.b (bytes a.initial.mem) m q
  fixed : FixedGate a.b q.app.gate
  unseen : ∀ i, q.app.changed i = none

theorem appLocation (a : Invocation os) :
    a.b.entry + 1020 = a.b.entry + BitVec.ofNat 64 (Call.application.next os.profile) := by
  cases os <;> rfl

theorem appLocated (e : Loaded l a) (z : AppImage a d) :
    AppFrames.Registered.Located (a.calls (appSite os.profile)) d.calls
      (appBuf os.profile a.b q (a.b.entry+1020) d.targets) :=
  ⟨Call.application.target e.located,resume_eq e .application,z.target⟩

theorem AtApp.linked (d : AppMap os.profile) (h : AtApp a m q s) (e : Loaded l a) :
    AppFrames.Registered.callerBinding (a.calls (appSite os.profile))
      (appBuf os.profile a.b q (a.b.entry+1020) d.targets) s.mem.read8
      (fun v n => s.mem.canExec v n = true) := by
  have im : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (h.frame.text e).linked
  apply appLinked e.geometry e.incoming.1 e.located e.link im
  · intro v n hit
    exact (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans (e.executable _ _ hit)
  · exact h.data.room

end Quic.FramesOut.ARM64
