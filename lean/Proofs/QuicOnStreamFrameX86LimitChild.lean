import Proofs.QuicOnStreamFrameX86LimitGrant
import Proofs.QuicRxLimitsX86_64


namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem limitVerified (o : Quic.RxLimits.X86_64.OS) :
    Equal (RxLimits.requirements (Quic.RxLimits.X86_64.registered o)) := by
  cases o
  case linux => exact Quic.RxLimits.X86_64.linux_equal
  case macos => exact Quic.RxLimits.X86_64.macos_equal
  case windows => exact Quic.RxLimits.X86_64.windows_equal

def creditTrace (a : Invocation os) := Quic.RxLimits.X86_64.callTrace (limitKey a.input os.profile)

theorem creditBound (a : Invocation os) : (creditTrace a).length ≤ 40 := by
  let p := limitKey a.input os.profile
  simpa only [creditTrace,Quic.RxLimits.X86_64.callTrace,List.length_map] using
    (Quic.RxLimits.X86_64.route_valid p.state p.request).2

structure Limited (a : Invocation os) (s t : Cpu) : Prop where
  keep : Quic.RxLimits.X86_64.preserved s t
  pc : t.rip = a.b.limitsResume os.profile
  live : t.ms = none
  status : t.regs.rax = 0
  stack : t.regs.rsp = s.regs.rsp + 8
  memory : t.mem = Quic.RxLimits.X86_64.modifiedMemory (limitKey a.input os.profile) s.mem

theorem limitChild {m : Bytes} (e : Loaded load a) (lease : LimitLease a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena) :
    ∃ t, Route engine os.profile a.b (children a) [.limits (creditTrace a)] s t ∧ Limited a s t := by
  have h := limitLoaded e lease k nz same
  have pub := limitPublic e k nz same
  obtain ⟨t,path,keep,pc,live,status,stack,mem⟩ :=
    Quic.RxLimits.X86_64.callExecution (limitOS os) (limitLoad a) s h
  rw [pub] at path pc mem
  have step : Quic.RxLimits.X86_64.Executes a.b.limitsEntry (a.b.limitsResume os.profile)
      (creditTrace a) s t := path
  refine ⟨t,?_,keep,pc,live,status,stack,mem⟩
  apply Route.call .limits (congrArg some k.pc)
    (show limitsRun a s t from ⟨_,step⟩)
  · refine ⟨limitOS os,limitLoad a,creditTrace a,rfl,limitLoadEq a,h,?_,limitVerified _⟩
    rw [limitEntry e,limitResume e]
    exact step
  · rintro u ⟨es,actual⟩
    exact (Quic.RxLimits.X86_64.run_unique step actual).2

end Quic.OnStreamFrame.X86_64
