import Proofs.QuicConnDeadlineARM64Tick
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)

open Quic.WakeAt.ARM64 (inputPtr outputPtr)
variable {j : Fin 8} {time prior : Address}

structure Ready (c : Call os) (j : Fin 8) (time prior : Address) (s : State) : Prop where
  mem : Kept c s
  pc : s.pc = c.d.target
  live : s.status = .Running
  sp : s.sp = c.d.base
  link : reg s 30 = c.d.resume os.profile j
  input : inputPtr s = c.d.candidate os.profile j
  output : outputPtr s = c.d.wake
  read : s.mem.read64 (c.d.candidate os.profile j) = time
  current : s.mem.read64 c.d.wake = prior

theorem resumeEq (d : Data os.profile) (j : Fin 8) :
    (d.ch j).actualCall + 4 = d.resume os.profile j := by
  rw [nestedCall]
  cases os <;> rfl

theorem admitted (r : Ready c j time prior s) :
    WakeAt.ARM64.Entry os (c.d.ch j) s := by
  obtain ⟨a,v,rd,sep⟩ := c.loans.candidate j
  have code : c.d.child.size = 28 := by cases os <;> rfl
  have valid : (Region.mk c.d.target 28).Valid := by
    have h := c.loans.childValid
    unfold Region.Valid at h
    rw [code] at h
    exact h
  have align : c.d.base.toNat % 16 = 0 := by
    have h := c.loans.base
    cases os <;> exact h
  refine ⟨r.live,?_,r.pc.trans (c.d.dest j).symm,r.link.trans (resumeEq c.d j).symm,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [c.d.dest];exact wakeImage r.mem
  · rw [r.input];exact a
  · rw [r.output];exact c.loans.alignment.2.2
  · rw [r.sp];exact align
  · rw [r.input];exact v
  · rw [r.output];exact c.loans.wake
  · rw [c.d.dest];exact valid
  · rw [r.input];exact r.mem.readable _ _ (c.read _ _ (.inl rd))
  · rw [r.output];exact r.mem.readable _ _ (c.read _ _ (.inr (selfInside c.d.output)))
  · rw [r.output,r.mem.writeable];exact c.write _ _ (.inr (selfInside c.d.output))
  · rw [r.input,r.output];exact sep
  · rw [r.output,c.d.dest]
    intro i k hi hk
    exact c.loans.protectedCode (i := i) (by rwa [code]) hk
  · rw [r.output]
    apply c.loans.linked j (Kept.loaded r.mem)
    exact (r.mem.executable _ _).trans (c.exec _ _ (c.loans.edge j).2)

theorem entered (r : Ready c j time prior s) :
    ∃ t, Invocation (wake os) c.d j time prior s t := by
  apply invoke (wake os) (wakeEqual os) (admitted r)
  change WakeAt.Registered.Public.mk _ _ _ _ _ _ _ = _
  simp only [Args.key,WakeAt.ARM64.input,WakeAt.ARM64.current,c.d.dest,r.input,r.output,
    r.sp,resumeEq,r.read,r.current]

end Quic.ConnDeadline.ARM64
