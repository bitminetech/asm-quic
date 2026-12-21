import Proofs.QuicFramesOutMarked
import Expected.QuicFramesOutX86MarkCall
import Proofs.QuicFramesOutX86ThroughRecord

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
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

variable {c : GateUse}
open Quic.StreamFree.Registered (wordAt)

structure BeforeMark (a : Invocation os) (m : Bytes) (n : Nat)
    (c : GateUse) (s : Cpu) : Prop where
  active : Active a s (callOffset (markCall c)) n
  bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)
  flags : s.regs.rdi = a.b.packet+40

structure AtMark (a : Invocation os) (m : Bytes) (c : GateUse) (s : Cpu) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)
  pc : s.rip = a.b.child .mark
  live : s.ms = none
  sp : s.regs.rsp = childSP os.profile a.b
  flags : s.regs.rdi = a.b.packet+40
  direction : s.flags.df = false
  link : s.mem.readSize .q s.regs.rsp = resume a.b (markCall c)

theorem enterMark (e : Loaded l a) (z : MarkImage a) (h : BeforeMark a m n c s) :
    let t := invoke a.b (markCall c) s
    Path engine os.profile a.b [callEvent os.profile a.b (markCall c)] s t ∧ AtMark a m c t := by
  intro t
  have dest : canonical (a.b.child (markCall c).kind) = true := by
    rw [markKind]
    apply (z.executable _ _).2
    simp [markCode,Region.Contains]
    cases os <;> decide
  obtain ⟨path,r⟩ := launch (markCall c) e h.active h.bank dest
  have pc := r.pc
  rw [markKind] at pc
  exact ⟨path,r.frame,r.bank,pc,r.live,r.sp,h.flags,r.direction,r.link⟩

theorem markResume (e : Loaded l a) (c : GateUse) :
    resume a.b (markCall c) = continuation (a.calls (markSite os.profile c)) := by
  rw [resume_eq e,markIndex]

theorem AtMark.flagWord {w : UInt64} (h : AtMark a m c s) (e : Loaded l a)
    (value : wordAt m (a.b.packet+40) = w.toBitVec) :
    s.mem.readSize .q (a.b.packet+40) = w.toBitVec :=
  (Quic.TPWrite.X86_64.read_word _ _ (subvalid e.geometry.record e.geometry.packetFlagsRange)).trans
    ((sameWord e.geometry.record e.geometry.packetFlagsRange (fun _ => h.bank.record e.geometry)).trans value)

end Quic.FramesOut.X86_64
