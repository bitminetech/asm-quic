import Proofs.QuicStreamTellX86CreditFrame
import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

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
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Cpu}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

theorem creditBack {log : CreditLog} (e : Loaded l a) (act : Active a s (callOffset .credit)) :
    let u := invoke a.b .credit s
    AtCredit a m u → creditWitness a u t log →
    creditPublic a u = creditKey os.profile a.b a.calls q state →
    Quic.StreamCredit.Completed (Quic.StreamCredit.X86_64.registered (creditOS os)) (creditLoad os (a.calls (creditSite os.profile))) u log t →
      Active a t (callOffset .credit + 5) := by
  intro u k w key done
  have saved := creditFrame e k key done
  obtain ⟨pc,live,sp,regs,rest⟩ := done.abi
  rw [creditResume] at pc
  have link : resume a.b .credit = continuation (a.calls (creditSite os.profile)) := resume_eq e _
  rw [← link] at pc
  obtain ⟨df,_,shell⟩ := rest
  have ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u := by
    have a1 := congrArg Cpu.fsBase shell
    have a2 := congrArg Cpu.gsBase shell
    have a3 := congrArg Cpu.xmm shell
    have a4 := congrArg Cpu.mxcsr shell
    have a5 := congrArg Cpu.mmx shell
    exact Prod.ext df (Prod.ext a1 (Prod.ext a2 (Prod.ext a3 (Prod.ext a4 a5))))
  have top : t.regs.rsp = a.b.fp os.profile := by
    change t.regs.rsp = u.regs.rsp+8 at sp
    rw [sp,k.launched.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    simp
    exact BitVec.sub_add_cancel _ _
  exact ⟨saved,pc,top,
    (regs .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.arena,
    (regs .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.actions,
    (regs .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.stream,
    (regs .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.connection,
    live,df.trans act.direction,ambient.trans act.ambient⟩

end Quic.StreamTell.X86_64
