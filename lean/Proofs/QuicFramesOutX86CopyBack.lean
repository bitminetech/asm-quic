import Proofs.QuicFramesOutX86CopyRun
import Proofs.QuicFramesOutCryptoPlan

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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


variable {t : Cpu} {d : Nat}

theorem copyBack (e : Loaded l a) (act : Active a s 926 d) :
    let u := invoke a.b .cryptoCopy s
    AtCopy a q n u → CopyDone a q n u t → Active a t 931 d := by
  intro u h done
  have g := e.geometry
  obtain ⟨raw,⟨_,_,pc⟩,_,rest⟩ := done.witness
  have link : resume a.b .cryptoCopy = continuation (a.calls (copySite os.profile)) := resume_eq e _
  rw [← link] at pc
  have frame : Framed a t := by
    apply h.frame.extend
    intro v away
    have miss : ¬ Copy.Inside (payload a q n).dst (payload a q n).count v := by
      intro hit
      exact away (.inr (.inr (.inl (submem (h.room.dst g) hit))))
    rw [done.memory,if_neg miss]
  have df : t.flags.df = u.flags.df := congrArg Prod.fst done.ambient
  have sp := done.sp
  have top : t.regs.rsp = a.b.fp os.profile := by
    change t.regs.rsp = u.regs.rsp+8 at sp
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    simp
    exact BitVec.sub_add_cancel _ _
  exact ⟨frame,pc,top,
    (done.regs .r15 (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans act.arena,
    (done.regs .r14 (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans act.sprec,
    (done.regs .rbp (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans act.space,
    (done.regs .rbx (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans act.connection,
    (done.regs .r12 (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans act.cursor,
    (done.regs .r13 (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans act.limit,
    done.live,df.trans act.direction,done.ambient.trans act.ambient⟩

end Quic.FramesOut.X86_64
