import Proofs.QuicAppFramesARM64MarkSetup
namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

variable {c : Control}
open Quic.StreamFree.Registered (wordAt)

structure AtMark (a : Invocation os) (m : Bytes) (c : Control) (s : Arm64.State) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)
  pc : s.pc = a.b.child .mark
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  flags : reg s 0 = a.b.packet+40
  link : reg s 30 = resume a.b (markCall c)

theorem enterMark (e : Loaded l a) (h : BeforeMark a m n c s) :
    let t := invoke a.b (markCall c) s
    Path engine os.profile a.b [callEvent a.b (markCall c)] s t ∧ AtMark a m c t := by
  intro t
  have act := h.active
  have path := invokePath (markCall c) e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have pc : t.pc = a.b.child .mark := congrArg a.b.child (markKind c)
  exact ⟨path,act.frame,h.bank,pc,act.live,act.sp.trans top.symm,h.flags,rfl⟩

theorem markResume (e : Loaded l a) (c : Control) :
    resume a.b (markCall c) = continuation (a.calls (markSite os.profile c)) := by
  rw [resume_eq e,markIndex]

theorem AtMark.flagWord {w : UInt64} (h : AtMark a m c s) (e : Loaded l a)
    (value : wordAt m (a.b.packet+40) = w.toBitVec) :
    s.mem.read64 (a.b.packet+40) = w.toBitVec :=
  (Quic.TPWrite.ARM64.read_word _ _ (subvalid e.geometry.record e.geometry.packetFlagsRange)).trans
    ((sameWord e.geometry.record e.geometry.packetFlagsRange (fun _ => h.bank.record e.geometry)).trans value)

end Quic.AppFrames.ARM64
