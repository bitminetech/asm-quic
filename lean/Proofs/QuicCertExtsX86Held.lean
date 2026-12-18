import Proofs.QuicCertExtsX86Borrow

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



structure Kept (s t : Cpu) : Prop where
  base : t.regs.rbx = s.regs.rbx
  pos : t.regs.rbp = s.regs.rbp
  stop : t.regs.r12 = s.regs.r12
  out : t.regs.r14 = s.regs.r14
  table : t.regs.r15 = s.regs.r15
  limit : t.regs.r13 = s.regs.r13
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s

theorem Kept.chain {u : Cpu} (x : Kept s t) (y : Kept t u) : Kept s u :=
  ⟨y.base.trans x.base,
   y.pos.trans x.pos,
   y.stop.trans x.stop,
   y.out.trans x.out,
   y.table.trans x.table,
   y.limit.trans x.limit,
   y.ambient.trans x.ambient⟩

theorem Kept.live {off pc : Nat} (x : Kept s t) (h : Live a s off)
    (atPC : At a t pc) (sp : t.regs.rsp = frameBase a.b)
    (bank : Bank a (bytes t.mem)) : Live a t pc :=
  ⟨atPC,sp,bank,x.ambient.trans h.ambient,x.out.trans h.out⟩

theorem Kept.ready {off pc i n : Nat} (x : Kept s t) (h : Ready a s off i n)
    (live : Live a t pc) : Ready a t pc i n :=
  ⟨live,x.base.trans h.base,x.pos.trans h.pos,x.stop.trans h.stop,x.table.trans h.table⟩

theorem Kept.der {j : Site} {i : Nat} {bs : List UInt8} (r : Resumed a s t j i bs) :
    Kept s t := by
  have h := r.kept
  constructor
  · exact h.1 .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have ext := h.2.2.2
    unfold Quic.HeapFree.X86_64.ambient
    rw [h.2.1]
    have eq := congrArg (fun u : Cpu => (s.flags.df,u.fsBase,u.gsBase,u.xmm,u.mxcsr,u.mmx)) ext
    exact eq

theorem returnCell (g : Geometry os.profile a.b) :
    inside (a.b.scratch os.profile) (frameBase a.b - 8) 8 ∧
    (frameBase a.b - 8).toNat = workStart os.profile a.b ∧
    (frameBase a.b - 8).toNat + 8 ≤ (a.b.stage os.profile).toNat := by
  have sz : os.profile.stack = 8 := by cases os <;> rfl
  have eq : frameBase a.b - 8 = a.b.childSP os.profile := by
    rw [Buffers.childSP,frame_eq _ os,sz];rfl
  rw [eq]
  have pos := g.facts.fp
  have ord := g.facts.stage
  have endAt := g.facts.stop
  have high := a.b.sp.isLt
  have stage : (a.b.stage os.profile).toNat = (a.b.fp os.profile).toNat + 32 := by
    have add : a.b.stage os.profile = a.b.fp os.profile + BitVec.ofNat 64 32 := by cases os <;> rfl
    rw [add,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 32 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have cell := g.nested
  rw [sz] at cell
  refine ⟨cell,?_⟩
  rw [g.facts.start,workStart]
  omega

structure Prepared (a : Invocation os) (s t : Cpu) (pc i n : Nat) : Prop where
  live : Live a t pc
  kept : Kept s t
  args : Arguments os.profile a.b (bytes t.mem) i n
  memory : bytes t.mem = descriptor os.profile a.b (bytes s.mem) i n

end Quic.CertExts.X86_64
