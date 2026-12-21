import Proofs.QuicConnTellX86VisitSeen
import Proofs.QuicConnTellVisitBank

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}

variable {z : VisitLinks os.profile} {prior tx : List Nat} {x : Stream} {xs : List Stream}
    {t : Cpu} {v : Address} {m : Bytes} {slots : List (Nat × Address)}

open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)

theorem extendVisit {first last : Nat} (h : Framed a s)
    (fr : VisitFrame os.profile a.b (bytes s.mem) (bytes t.mem) first last) :
    Framed a t := by
  apply h.extend
  intro v away
  have eq := fr.byAddress v away
  exact congrArg UInt8.toBitVec ((bytes_address t.mem v).symm.trans (eq.trans (bytes_address s.mem v)))

theorem VisitArgs.back (args : VisitArgs a s) (e : Loaded l a)
    (ptr : s.regs.rbp = v) {first last : Nat} :
    let u := invoke a.b .visit s
    Launched a m slots .visit u →
    StreamTell.X86_64.restores (visitInput a z u prior x xs tx) t →
    VisitFrame os.profile a.b (bytes u.mem) (bytes t.mem) first last →
    Active a t 397 ∧ t.regs.rbp = v := by
  intro u launched abi fr
  have pc : t.rip = visitReturn a.calls := abi.1
  have ret : resume a.b .visit = visitReturn a.calls := resume_eq e .visit
  rw [← ret] at pc
  obtain ⟨_,sp,live,keep,env⟩ := abi
  change t.regs.rsp = u.regs.rsp + 8 at sp
  rw [launched.sp,childSP,xstack] at sp
  have top : t.regs.rsp = a.b.fp os.profile := sp.trans (BitVec.sub_add_cancel _ _)
  have amb : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := env
  have df : t.flags.df = s.flags.df := congrArg Prod.fst amb
  exact ⟨⟨extendVisit launched.frame fr,pc,top,
    (keep .r15 (by simp [HeapFree.X86_64.preserved])).trans args.active.arena,
    (keep .r14 (by simp [HeapFree.X86_64.preserved])).trans args.active.actions,
    (keep .r12 (by simp [HeapFree.X86_64.preserved])).trans args.active.reserve,
    (keep .rbx (by simp [HeapFree.X86_64.preserved])).trans args.active.connection,
    live,df.trans args.active.direction,amb.trans args.active.ambient⟩,
    (keep .rbp (by simp [HeapFree.X86_64.preserved])).trans ptr⟩

end Quic.ConnTell.X86_64
