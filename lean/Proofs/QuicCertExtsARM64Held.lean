import Proofs.QuicCertExtsARM64Borrow

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



structure Kept (s t : State) : Prop where
  base : reg t 19 = reg s 19
  pos : reg t 20 = reg s 20
  stop : reg t 21 = reg s 21
  out : reg t 23 = reg s 23
  table : reg t 24 = reg s 24
  limit : reg t 22 = reg s 22
  oid : reg t 25 = reg s 25
  width : reg t 26 = reg s 26
  critical : reg t 27 = reg s 27
  packed : reg t 28 = reg s 28
  reserved : t.regs.read 18 = s.regs.read 18
  vector : t.vregs = s.vregs
  thread : t.tpidrEl0 = s.tpidrEl0
  fpsr : t.fpsr = s.fpsr

theorem Kept.chain {u : State} (x : Kept s t) (y : Kept t u) : Kept s u :=
  ⟨y.base.trans x.base,
   y.pos.trans x.pos,
   y.stop.trans x.stop,
   y.out.trans x.out,
   y.table.trans x.table,
   y.limit.trans x.limit,
   y.oid.trans x.oid,
   y.width.trans x.width,
   y.critical.trans x.critical,
   y.packed.trans x.packed,
   y.reserved.trans x.reserved,
   y.vector.trans x.vector,
   y.thread.trans x.thread,
   y.fpsr.trans x.fpsr⟩

theorem Kept.live {off pc : Nat} (x : Kept s t) (h : Live a s off)
    (atPC : At a t pc) (sp : t.sp = frameBase a.b)
    (bank : Bank a (bytes t.mem)) : Live a t pc :=
  ⟨atPC,sp,bank,x.out.trans h.out,x.vector.trans h.vector,x.thread.trans h.thread,
    x.fpsr.trans h.fpsr,x.reserved.trans h.reserved,rfl⟩

theorem Kept.ready {off pc i n : Nat} (x : Kept s t) (h : Ready a s off i n)
    (live : Live a t pc) : Ready a t pc i n :=
  ⟨live,x.base.trans h.base,x.pos.trans h.pos,x.stop.trans h.stop,x.table.trans h.table⟩

theorem Kept.der {j : Site} {i : Nat} {bs : List UInt8} (r : Resumed a s t j i bs) :
    Kept s t := by
  have h := r.kept
  constructor
  · exact h.1 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have eq := congrArg State.vregs h.2
    exact eq
  · have eq := congrArg State.tpidrEl0 h.2
    exact eq
  · have eq := congrArg State.fpsr h.2
    exact eq

structure Prepared (a : Invocation os) (s t : State) (pc i n : Nat) : Prop where
  live : Live a t pc
  kept : Kept s t
  args : Arguments os.profile a.b (bytes t.mem) i n
  memory : bytes t.mem = descriptor os.profile a.b (bytes s.mem) i n

end Quic.CertExts.ARM64
