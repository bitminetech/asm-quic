import Proofs.QuicFramesOutX86AppEvidence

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

variable {t : Cpu} {q : Quic.FramesOut.State} {d : AppMap os.profile}

theorem appBack (act : Active a s (callOffset .application) q.app.wire.length) (e : Loaded l a) :
    let u := invoke a.b .application s
    AtApp a m q u → AppEvidence a d q u t → Active a t 1112 q.app.wire.length := by
  intro u h done
  have g := e.geometry
  have frame : Framed a t := h.frame.extend (Quic.StreamAdvance.X86_64.MemoryFrame.weaken
    done.frame (fun _ hit => g.appWritable (targets := d.targets) (r := a.b.entry+1112) h.data.room hit))
  obtain ⟨pc,sp,live,keep,ambient⟩ := done.abi
  have df : t.flags.df = u.flags.df := congrArg Prod.fst ambient
  have top : t.regs.rsp = a.b.fp os.profile := by
    change t.regs.rsp = u.regs.rsp+8 at sp
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    simp
    exact BitVec.sub_add_cancel _ _
  exact ⟨frame,pc,top,
    (keep .r15 (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans act.arena,
    (keep .r14 (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans act.sprec,
    (keep .rbp (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans act.space,
    (keep .rbx (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans act.connection,
    (keep .r12 (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans act.cursor,
    (keep .r13 (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans act.limit,
    live,df.trans act.direction,ambient.trans act.ambient⟩

end Quic.FramesOut.X86_64
