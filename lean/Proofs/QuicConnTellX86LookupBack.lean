import Proofs.QuicConnTellX86LookupSetup
import Proofs.QuicConnTellListWrite

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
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

variable {slots : List (Nat × Address)}

variable {idx : Nat} {t : Cpu} {es : StreamAtLog}

theorem lookupIndex (p : Profile) : Call.lookup.index p = lookupSite p := rfl

theorem LookupArgs.startLookup (h : LookupArgs a s) (e : Loaded l a) :
    let u := invoke a.b .lookup s
    Launched a m slots .lookup u → AtLookup a u := by
  intro u k
  have ret := k.link
  rw [resume_eq e,lookupIndex] at ret
  have pc := k.pc
  exact ⟨k.frame,k.live,pc,h.active.arena,h.table,h.index,h.output,k.sp,ret,k.direction⟩

theorem LookupArgs.backLookup (h : LookupArgs a s) (e : Loaded l a) :
    let u := invoke a.b .lookup s
    Launched a m slots .lookup u → LookupReturn a u t idx es →
      Active a t (callOffset .lookup + 5) ∧ (t.regs.rbp = s.regs.rbp) := by
  intro u launched done
  have pc := done.pc
  rw [← lookupIndex,← resume_eq e] at pc
  have kept := done.keep
  have env := done.ambient
  simp only [StreamAt.X86_64.nonvolatile,Prod.mk.injEq] at kept
  simp only [StreamAt.X86_64.ambient,Prod.mk.injEq] at env
  obtain ⟨bx,bp,r12,_,actions,arena⟩ := kept
  obtain ⟨fs,gs,xmm,mxcsr,mmx,df⟩ := env
  refine ⟨?_,bp⟩
  refine ⟨done.frame,pc,done.sp,arena.trans h.active.arena,actions.trans h.active.actions,
    r12.trans h.active.reserve,bx.trans h.active.connection,done.live,df.trans h.active.direction,?_⟩
  rw [← h.active.ambient]
  change Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u
  unfold Quic.HeapFree.X86_64.ambient
  rw [df,fs,gs,xmm,mxcsr,mmx]

end Quic.ConnTell.X86_64
