import Proofs.QuicConnDeadlineX86_64Tick
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

variable {j : Fin 8} {time prior : Address}

structure Ready (c : Call os) (j : Fin 8) (time prior : Address) (s : Cpu) : Prop where
  mem : Kept c s
  pc : s.rip = c.d.target
  live : s.ms = none
  sp : s.regs.rsp = c.d.base
  link : s.mem.readSize .q c.d.base = c.d.resume os.profile j
  df : s.flags.df = false
  input : s.regs.rdi = c.d.candidate os.profile j
  output : s.regs.rsi = c.d.wake
  read : s.mem.readSize .q (c.d.candidate os.profile j) = time
  current : s.mem.readSize .q c.d.wake = prior

theorem resumeEq (d : Data os.profile) (j : Fin 8) :
    (d.ch j).actualCall + 5 = d.resume os.profile j := by
  rw [nestedCall]
  cases os <;> rfl

theorem wakeImage (f : Kept c s) :
    WakeAt.X86_64.memoryImage c.d.target s.mem = WakeAt.Registered.image os.profile := by
  have len : (childBytes os.profile).length = 14 := by cases os <;> rfl
  have image : WakeAt.Registered.image os.profile = childBytes os.profile := by cases os <;> rfl
  rw [image]
  apply List.ext_getElem
  · simp [WakeAt.X86_64.memoryImage,len]
  · intro i hi hj
    simp only [WakeAt.X86_64.memoryImage,List.getElem_map,List.getElem_range]
    exact congrArg UInt8.ofBitVec ((Kept.loaded f).wake i hj)

theorem childRet (c : Call os) (j : Fin 8) : canonical (c.d.resume os.profile j) = true :=
  c.canon c.d.code (by simp [Data.texts]) _ (c.loans.returnSite j)

theorem admitted (r : Ready c j time prior s) :
    Nonempty (WakeAt.X86_64.Entry os (c.d.ch j) s) := by
  obtain ⟨a,v,rd,sep⟩ := c.loans.candidate j
  have size : c.d.child.size = 14 := by cases os <;> rfl
  have stack : c.d.stack.size = 56 := by cases os <;> rfl
  have base : Within ⟨c.d.base,8⟩ c.d.stack := by
    simpa [atByte] using portion c.loans.stackOk (i := 0) (n := 8) (by rw [stack]; decide)
  have link : s.mem.readSize .q s.regs.rsp = c.d.resume os.profile j := by rw [r.sp,r.link]
  refine ⟨⟨c.d.w.readable,c.d.w.exclusive,c.d.w.executable,r.live,?_,r.pc.trans (c.d.dest j).symm,
    ?_,link.trans (resumeEq c.d j).symm,?_,?_,?_,?_,r.df,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [c.d.dest];exact wakeImage r.mem
  · rw [c.d.dest]
    exact c.canon c.d.child (by simp [Data.texts]) _ (member c.loans.childValid (i := 11) (by rw [size];decide))
  · rw [link];exact childRet c j
  · rw [r.input];exact a
  · rw [r.output];exact c.loans.alignment.2.2
  · rw [r.sp];have h := c.loans.base; cases os <;> exact h
  · rw [r.input];exact v
  · rw [r.output];exact c.loans.wake
  · rw [r.sp];exact base.1
  · rw [c.d.dest]
    have h := c.loans.childValid
    unfold Region.Valid at h
    rw [size] at h
    exact h
  · rw [r.input];exact fun _ hi => c.loans.candidateRead j hi
  · rw [r.output];exact fun _ hi => (c.loans.reads _ (by simp) _ (member c.loans.wake hi)).1
  · rw [r.output];exact fun _ hi => c.loans.writes _ (.inr (member c.loans.wake hi))
  · rw [r.sp];exact fun _ hi => (c.loans.reads _ (by simp [Data.inputs]) _ (base.sub (member base.1 hi))).1
  · rw [c.d.dest]
    exact fun i hi => c.loans.exec (r := c.d.child) (by simp [Data.texts]) (member c.loans.childValid (i := i) (by rwa [size]))
  · rw [r.input,r.output];exact sep
  · rw [r.sp,r.output]
    intro i k hi hk eq
    apply c.loans.outOfStack (i := i) (by rw [stack];omega)
    unfold atByte
    rw [eq]
    exact member c.loans.wake hk
  · rw [r.output,c.d.dest]
    intro i k hi hk
    exact c.loans.protectedCode (i := i) (by rwa [size]) hk
  · rw [r.output]
    exact c.loans.linked j (Kept.loaded r.mem) _ (c.loans.linkExec j)

theorem entered (r : Ready c j time prior s) :
    ∃ t, Invocation (wake os) c.d j time prior s t := by
  apply invoke (wake os) (wakeEqual os) (admitted r)
  change WakeAt.Registered.Public.mk _ _ _ _ _ _ _ = _
  simp only [Args.key,WakeAt.X86_64.input,WakeAt.X86_64.current,c.d.dest,r.input,r.output,
    r.sp,resumeEq,r.read,r.current]

end Quic.ConnDeadline.X86_64
