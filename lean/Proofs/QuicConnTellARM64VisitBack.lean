import Proofs.QuicConnTellARM64VisitSeen
import Proofs.QuicConnTellVisitBank

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}

variable {z : VisitLinks os.profile} {prior tx : List Nat} {x : Stream} {xs : List Stream}
    {t : Arm64.State} {v : Address} {m : Bytes} {slots : List (Nat × Address)}

open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)

theorem extendVisit {first last : Nat} (h : Framed a s)
    (fr : VisitFrame os.profile a.b (bytes s.mem) (bytes t.mem) first last)
    (perm : ∀ v, t.mem.perm v = s.mem.perm v)
    (read : ∀ v n, s.mem.canRead v n = true → t.mem.canRead v n = true) :
    Framed a t := by
  apply h.extend
  refine ⟨?_,perm,read⟩
  intro v away
  have eq := fr.byAddress v away
  exact congrArg UInt8.toBitVec ((bytes_address t.mem v).symm.trans (eq.trans (bytes_address s.mem v)))

theorem VisitArgs.back (args : VisitArgs a s) (e : Loaded l a)
    (ptr : reg s 20 = v) {first last : Nat} :
    let u := invoke a.b .visit s
    Launched a m slots .visit u →
    StreamTell.ARM64.restores (visitInput a z u prior x xs tx) t →
    VisitFrame os.profile a.b (bytes u.mem) (bytes t.mem) first last →
    Active a t 376 ∧ reg t 20 = v := by
  intro u launched abi fr
  have pc : t.pc = visitReturn a.calls := abi.1
  have ret : resume a.b .visit = visitReturn a.calls := resume_eq e .visit
  rw [← ret] at pc
  obtain ⟨_,sp,live,vec,keep,perm,read⟩ := abi
  exact ⟨⟨extendVisit launched.frame fr perm read,pc,sp.trans args.active.sp,
    (keep 27 (by decide)).trans args.active.arena,(keep 28 (by decide)).trans args.active.actions,
    (keep 21 (by decide)).trans args.active.reserve,(keep 19 (by decide)).trans args.active.connection,
    live,vec.trans args.active.vectors,(keep 18 (by decide)).trans args.active.platform⟩,
    (keep 20 (by decide)).trans ptr⟩

end Quic.ConnTell.ARM64
