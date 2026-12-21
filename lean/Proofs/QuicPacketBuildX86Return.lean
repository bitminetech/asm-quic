import Proofs.QuicPacketBuildX86Publish

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile} {t : Cpu} {es : FramesLog}

open Quic.StreamFree.Registered (wordAt written)
open Quic.TPWrite.X86_64 (read_word)

def successLog (b : Buffers) : List Event :=
  [⟨b.entry+534,2,[]⟩]

theorem successScope (e : Loaded l a) : Scoped os.profile a.b (successLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 534)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def reportLog (b : Buffers) (n : Nat) (p : Profile) : List Event :=
  inspectLog p b ++ if n = 0 then [] else publishLog p b

theorem throughReport (e : Loaded l a) (c : AfterFrames a s) (rest : Children Cpu) :
    ∃ t, Route engine os.profile a.b rest
      ((reportLog a.b (payloadSize a.b (bytes a.initial.mem)) os.profile).map Observation.step) s t ∧ AtReturn a t := by
  obtain ⟨u,run,ready⟩ := checkCount e c
  unfold reportLog
  by_cases take : payloadSize a.b (bytes a.initial.mem) = 0
  · rw [if_pos take] at ready
    rw [if_pos take,List.append_nil]
    exact ⟨u,.block run (inspectScope e),ready⟩
  · rw [if_neg take] at ready
    rw [if_neg take,List.map_append]
    obtain ⟨t,put,done⟩ := publish e ready take
    exact ⟨t,.append (.block run (inspectScope e)) (.block put (publishScope e)),done⟩

def finishLog (p : Profile) (b : Buffers) : List Event := successLog b ++ restoreLog p b

theorem throughReturn (e : Loaded l a) (c : AtReturn a s) (rest : Children Cpu) :
    ∃ t, Route engine os.profile a.b rest ((finishLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧ Published os.profile a.b (bytes a.initial.mem) (bytes t.mem) (kept a) := by
  have h := c.active
  let u := inst534 s
  have path : Path engine os.profile a.b (successLog a.b) s u := by
    have run := at_inst534 e h.frame h.live h.pc
    change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s u at run
    rw [h.pc] at run
    exact run
  have next : u.rip = a.b.entry+536 := by
    change s.rip+2 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have ready : Ready a u :=
    ⟨h.frame,h.live,next,h.sp,h.ambient,⟨fun d v hv => c.sent.bank.value d v (.tail _ hv)⟩⟩
  have code : u.regs.rax = 0 := rfl
  obtain ⟨t,back,regs,out,mem⟩ := epilogue e ready rest code
  rw [finishLog,List.map_append]
  refine ⟨t,.append (.block path (successScope e)) back,regs,out,?_⟩
  rw [mem]
  exact c.sent

end Quic.PacketBuild.X86_64
