import Proofs.QuicStreamTellX86CopyRun
import Proofs.QuicStreamTellMoved

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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
variable {m : Bytes} {q : Move} {n : Nat} {t : Cpu} {slots : List (Nat × Address)}

theorem copyBack (e : Loaded l a) (act : Active a s (callOffset .moveData))
    {off ptr : Address} (head : HeadReg s off) (base : BlockReg s ptr) (amount : Selected s n) :
    let u := invoke a.b .moveData s
    AtCopy a q n u → CopyDone a q n u t → Installed os.profile a.b m (bytes u.mem) slots →
      Active a t (callOffset .moveData + 5) ∧
      Installed os.profile a.b (copiedBytes q n m) (bytes t.mem) slots ∧
      HeadReg t off ∧ BlockReg t ptr ∧ Selected t n := by
  intro u h done bank
  obtain ⟨raw,⟨_,_,pc⟩,_,rest⟩ := done.witness
  have link : resume a.b .moveData = continuation (a.calls (copySite os.profile)) := resume_eq e _
  rw [← link] at pc
  have frame : Framed a t := by
    apply h.frame.extend
    intro v away
    have miss : ¬ Copy.Inside (payload a q n).dst (payload a q n).count v := by
      intro hit
      exact away (.inr (.inl (submem h.room.dst hit)))
    rw [done.memory,if_neg miss]
  have df : t.flags.df = u.flags.df := congrArg Prod.fst done.ambient
  have sp := done.sp
  have top : t.regs.rsp = a.b.fp os.profile := by
    change t.regs.rsp = u.regs.rsp+8 at sp
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    simp
    exact BitVec.sub_add_cancel _ _
  have installed := bank.copy e.geometry h.room (u := (bytes t.mem))
    (moved (Quic.StreamAdvance.X86_64.bytes_address _) (Quic.StreamAdvance.X86_64.bytes_address _) done.memory)
  exact ⟨⟨frame,pc,top,
    (done.regs .r15 (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans act.arena,
    (done.regs .r14 (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans act.actions,
    (done.regs .rbp (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans act.stream,
    (done.regs .rbx (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans act.connection,
    done.live,df.trans act.direction,done.ambient.trans act.ambient⟩,installed,
    (done.regs .r12 (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans head,
    (done.regs .r13 (by unfold Quic.HeapAlloc.X86_64.preserved;decide)).trans base,amount⟩

end Quic.StreamTell.X86_64
