import Expected.QuicFramesOutX86AppCall
import Proofs.QuicFramesOutX86AppUnique
import Proofs.QuicFramesOutX86Launch
import Proofs.QuicFramesOutAppPermissions
import Proofs.QuicFramesOutAppEffect
import Proofs.QuicFramesOutAppInput

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap os.profile}

structure AtApp (a : Invocation os) (m : Bytes) (q : Quic.FramesOut.State) (s : Cpu) : Prop
    extends Launched a m (appSlots os.profile a.b q (dataSlots a)) .application s where
  arena : s.regs.rdi = a.b.arena
  request : s.regs.rsi = scratchAt os.profile a.b 0
  packet : s.regs.rdx = a.b.packet
  output : s.regs.rcx = appOutput a.b q.app.wire.length
  report : s.regs.r8 = scratchAt os.profile a.b 32
  data : DataView os.profile a.b (bytes a.initial.mem) m q
  fixed : FixedGate a.b q.app.gate
  unseen : ∀ i, q.app.changed i = none

theorem appLocation (a : Invocation os) :
    a.b.entry + 1112 = a.b.entry + BitVec.ofNat 64 (Call.application.next os.profile) := by
  cases os <;> rfl

theorem appLocated (e : Loaded l a) (z : AppImage a d) :
    AppFrames.Registered.Located (a.calls (appSite os.profile)) d.calls
      (appBuf os.profile a.b q (a.b.entry+1112) d.targets) :=
  ⟨Call.application.target e.located,resume_eq e .application,z.target⟩

theorem AtApp.linked (d : AppMap os.profile) (h : AtApp a m q s) (e : Loaded l a) :
    AppFrames.Registered.callerBinding (a.calls (appSite os.profile))
      (appBuf os.profile a.b q (a.b.entry+1112) d.targets) s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  have im : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (h.frame.text e).wrapper
  apply appLinked e.geometry e.incoming.1 e.located e.link im
  · intro v n hit i hi
    exact (e.executable _ (offset_in e.geometry.code hit hi)).1
  · exact h.data.room

end Quic.FramesOut.X86_64
