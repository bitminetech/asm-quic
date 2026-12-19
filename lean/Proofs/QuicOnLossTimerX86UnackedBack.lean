import Proofs.QuicOnLossTimerX86UnackedEvidence
import Proofs.QuicOnLossTimerX86PostRoute
import Proofs.QuicOnLossTimerPost
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {r : SentRing}

structure UnackedSaved (a : Invocation os) (q : Space) (s : Cpu) : Prop where
  bank : Saved a (bytes s.mem)
  state : s.regs.r15 = a.b.state
  conn : s.regs.rbx = a.b.connection
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial


  index : s.regs.r13 = q.id
  saved : wordAt (bytes s.mem) (frameBase a.b) = spaceBase a.b.connection q


structure UnackedBack (a : Invocation os) (q : Space) (r : SentRing) (t : Cpu) : Prop where
  pending : Pending a q 464 (posted a.b (original a) q) t
  result : wordAt (bytes t.mem) (a.b.pnInput os.profile) = (probeFields a.b (original a) q r).sent.toBitVec

theorem UnackedEvidence.back (ev : UnackedEvidence a q r s t) (e : Loaded load a)
    (h : UnackedStart a q s) (c : UnackedSaved a q s) : UnackedBack a q r t := by
  have g := e.geometry
  let w := (probeFields a.b (original a) q r).sent.toBitVec

  let v := s.regs.rsp - 8
  have stack := g.unackedStack (a.calls 8) r q
  have area : inside (a.b.scratch os.profile) v 16 ∧
      v.toNat + 16 ≤ (a.b.fp os.profile).toNat := by
    unfold v
    rw [h.sp]
    cases os <;> exact stack
  have writtenAt : inside (a.b.scratch os.profile) v 8 := by
    have hit := area.1
    unfold inside at hit ⊢
    omega
  have loc : Local a v := by
    unfold Local
    rw [frame_eq _ os]
    have := area.2
    omega
  let u := { s with mem := CryptoUnacked.X86_64.savedMemory s }
  have saved : u.mem = s.mem.writeSize .q v s.regs.rbx := rfl
  obtain ⟨f0,eq0⟩ := store_at e h.framed (.inr writtenAt) saved
  obtain ⟨f,eq⟩ := store_at e f0 (.inr g.pnInput.write) ev.mem
  have bank := (c.bank.store e loc s.regs.rbx).store e (localInput e) w
  have st := Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) writtenAt
  have view := (h.view.stack g st s.regs.rbx).stack g g.pnInput.read w
  change bytes t.mem = written (bytes u.mem) (a.b.pnInput os.profile) w at eq
  rw [← eq0,← eq] at bank view
  obtain ⟨keeps,df,_,ambient⟩ := ev.keep
  have r15 : t.regs.r15 = s.regs.r15 := keeps .r15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rbx : t.regs.rbx = s.regs.rbx := keeps .rbx (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r13 : t.regs.r13 = s.regs.r13 := keeps .r13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨⟨⟨⟨ev.pc.trans (by cases os <;> rfl),ev.live,f⟩,?_,bank,?_⟩,view,
    r15.trans c.state,rbx.trans c.conn⟩,r13.trans c.index,?_⟩,?_⟩
  · rw [ev.stack,h.sp,Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl]
    exact BitVec.sub_add_cancel _ _
  · refine Eq.trans ?_ c.ambient
    have fs : t.fsBase = s.fsBase := by have x := congrArg Cpu.fsBase ambient;exact x
    have gs : t.gsBase = s.gsBase := by have x := congrArg Cpu.gsBase ambient;exact x
    have xmm : t.xmm = s.xmm := by have x := congrArg Cpu.xmm ambient;exact x
    have mx : t.mxcsr = s.mxcsr := by have x := congrArg Cpu.mxcsr ambient;exact x
    have mmx : t.mmx = s.mmx := by have x := congrArg Cpu.mmx ambient;exact x
    simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mmx]
  · have away : v.toNat + 8 ≤ (frameBase a.b).toNat := by
      rw [frame_eq _ os];have := area.2;omega
    have away2 : (frameBase a.b).toNat + 8 ≤ (a.b.pnInput os.profile).toNat := by
      rw [frame_eq _ os,g.pn_input_nat];omega
    rw [eq,eq0,wordPreserved _ _ _ _ (.inr away2),wordPreserved _ _ _ _ (.inl away)]
    exact c.saved
  · rw [eq];exact wordWritten _ _ _

end Quic.OnLossTimer.X86_64
