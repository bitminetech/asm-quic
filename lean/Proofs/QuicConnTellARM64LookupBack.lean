import Proofs.QuicConnTellARM64LookupSetup
import Proofs.QuicConnTellListWrite

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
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

variable {slots : List (Nat × Address)}

variable {idx : Nat} {t : Arm64.State} {es : StreamAtLog}

theorem lookupIndex (p : Profile) : Call.lookup.index p = lookupSite p := rfl

theorem LookupArgs.startLookup (h : LookupArgs a s) (e : Loaded l a) :
    let u := invoke a.b .lookup s
    Launched a m slots .lookup u → AtLookup a u := by
  intro u k
  have ret := k.link
  rw [resume_eq e,lookupIndex] at ret
  have pc := k.pc
  exact ⟨k.frame,k.live,pc,h.active.arena,h.table,h.index,h.output,k.sp,ret⟩

theorem LookupArgs.backLookup (h : LookupArgs a s) (e : Loaded l a) :
    let u := invoke a.b .lookup s
    Launched a m slots .lookup u → LookupReturn a u t idx es →
      Active a t (callOffset .lookup + 4) ∧ (reg t 20 = reg s 20) := by
  intro u launched done
  have pc := done.pc
  rw [← lookupIndex,← resume_eq e] at pc
  have vec := congrArg Arm64.State.vregs done.ambient
  change t.vregs = u.vregs at vec
  have sp := congrArg Arm64.State.sp done.ambient
  change t.sp = u.sp at sp
  refine ⟨?_,done.keep 20 (by decide) (by decide) (by decide) (by decide)⟩
  exact ⟨done.frame,pc,sp.trans h.active.sp,
    (done.keep 27 (by decide) (by decide) (by decide) (by decide)).trans h.active.arena,
    (done.keep 28 (by decide) (by decide) (by decide) (by decide)).trans h.active.actions,
    (done.keep 21 (by decide) (by decide) (by decide) (by decide)).trans h.active.reserve,
    (done.keep 19 (by decide) (by decide) (by decide) (by decide)).trans h.active.connection,
    done.live,vec.trans h.active.vectors,(done.keep 18 (by decide) (by decide) (by decide) (by decide)).trans h.active.platform⟩

end Quic.ConnTell.ARM64
