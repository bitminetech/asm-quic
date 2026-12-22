import Proofs.QuicOnAckARM64ThroughTimer
import Expected.QuicFrameAckARM64RecoveryGrant
import Proofs.QuicFrameAckARM64Issue
import Proofs.QuicFrameAckRecoveryLayout
import Expected.QuicOnAckARM64AllCalls

noncomputable section
namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

end Quic.OnAck.ARM64

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.StreamFree.Registered (submem)

variable {s : Arm64.State} {m : Bytes} {xs ys : Slots}

theorem recoveryLoaded (e : Loaded l a) (z : Recovery a)
    (h : Launched a m xs ys .recover s)
    (arena : reg s 0 = a.b.arena)
    (request : reg s 1 = cell os.profile a.b (ackAt os.profile))
    (ranges : reg s 2 = a.b.work+128) :
    Quic.OnAck.ARM64.Loaded (a.calls (recoverSite os.profile)) (z.invokeAt s) := by
  have layout := z.layout
  have g := e.geometry
  let env := z.grant s h.frame
  have entry : z.b.entry = (a.calls (recoverSite os.profile)).actualEntry :=
    layout.entry.trans (Call.recover.target e.located)
  have ret : z.b.ret = OnAck.Registered.continuation (a.calls (recoverSite os.profile)) :=
    z.ret.trans (resume_eq e .recover)
  refine ⟨rfl,z.nested,⟨entry,ret,z.targets⟩,z.geometry,?_,h.live,?_,?_,?_,?_,?_,?_,
    env.text,env.executable,env.readable,env.writable⟩
  · exact h.pc.trans layout.entry.symm
  · exact h.sp.trans layout.sp.symm
  · exact h.link.trans z.ret.symm
  · exact arena.trans layout.arena.symm
  · exact request.trans layout.request.symm
  · exact ranges.trans layout.addr.symm
  · apply recoveryBinding layout g e.incoming.1 e.located e.link
    · exact (Framed.text e h.frame).linked
    · intro v n hv
      change s.mem.canExec v n = true
      rw [Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame]
      exact e.executable v n hv

end Quic.FrameAck.ARM64
