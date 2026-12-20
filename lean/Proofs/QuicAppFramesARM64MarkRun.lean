import Proofs.QuicElicitARM64Baseline
import Expected.QuicAppFramesARM64MarkCall
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64MarkGrant

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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
variable {ring : Load os.profile}

variable {m : Bytes} {k : Control} {initial : UInt64}

structure MarkPost (s t : Arm64.State) (dest addr word : Address) : Prop where
  pc : t.pc = dest
  sp : t.sp = s.sp
  live : t.status = .Running
  regs : ∀ i : BitVec 5, i ≠ 0 → i ≠ 9 → t.regs.read i = s.regs.read i
  ambient : Elicit.ARM64.ambient t = Elicit.ARM64.ambient s
  status : reg t 0 = 0
  store : t.mem = s.mem.write64 addr word
  flags : ∀ i < 8, t.mem.read8 (addr + BitVec.ofNat 64 i) = AddRef.littleEndianByte word i

open Quic.Elicit.ARM64 (registered)

theorem markFetched (o : Elicit.ARM64.OS) (d : Load o.profile)
    (s : Arm64.State) (grant : (registered o).admitted d s) :
    ∃ t : Arm64.State, Elicit.ARM64.CountedSteps (Elicit.ARM64.program d.actualEntry) 5 s t ∧
      Elicit.Registered.trace o.profile ((registered o).publicKey d s) = Elicit.ARM64.modeledTrace d.actualEntry s ∧
      Elicit.Registered.Footprint o.profile ((registered o).publicKey d s) ∧
      MarkPost s t (d.actualCall+4) (s.readReg64 (.gpr 0)) ((registered o).word s) := by
  have eq : Quic.Baseline.Equal (registered o).Requirements := by
    cases o
    · exact Elicit.ARM64.linux_equal
    · exact Elicit.ARM64.windows_equal
    · exact Elicit.ARM64.macos_equal
  let m := registered o
  have exec : m.Execution := eq.terminationAndBounds
  obtain ⟨t,run⟩ := exec.1 d s grant
  have bounds : m.All (fun l s _ => Elicit.Registered.Footprint o.profile
      (m.publicKey l s)) := eq.memoryBounds
  have abi : m.All m.returned := eq.callingConvention.2
  have output : m.All (fun _ s t => m.Output s t) := eq.referenceOutput
  have status : m.All (fun _ _ t => m.status t = some Elicit.status) := eq.referenceStatus
  obtain ⟨store,_,bytes⟩ := output d s _ t grant run
  obtain ⟨pc,sp,live,regs,ambient⟩ := abi d s _ t grant run
  exact ⟨t,run.1,run.2,bounds d s _ t grant run,pc,sp,live,regs,ambient,Option.some.inj (status d s _ t grant run),
    store,fun i hi => Option.some.inj (bytes i hi)⟩

theorem AtMark.run (h : AtMark a m k s) (e : Loaded l a) (z : MarkImage a)
    (rest : Children Arm64.State) (value : Quic.StreamFree.Registered.wordAt m (a.b.packet+40) = initial.toBitVec) :
    ∃ t, markRun a.b s t ∧ (markChildren a rest).witness .mark s t (.inl (markLog os.profile a.b a.calls k)) ∧
      (∀ v, markRun a.b s v → t = v) ∧
      MarkPost s t (resume a.b (markCall k)) (a.b.packet+40) (Elicit.mark initial.toBitVec) := by
  have grant := h.granted e z
  let d := a.calls (markSite os.profile k)
  let key : Quic.Put24.Contract.Public :=
    ⟨d.actualEntry,s.readReg64 (.gpr 0),s.readReg64 (.gpr 0),s.sp,d.actualCall+4⟩
  have fetch : ∃ t : Arm64.State, Elicit.ARM64.CountedSteps (Elicit.ARM64.program d.actualEntry) 5 s t ∧
      Elicit.Registered.trace os.profile key = Elicit.ARM64.modeledTrace d.actualEntry s ∧
      Elicit.Registered.Footprint os.profile key ∧
      MarkPost s t (d.actualCall+4) (s.readReg64 (.gpr 0)) (Elicit.ARM64.referenceValue s) := by
    cases os
    · exact markFetched .linux _ s grant
    · exact markFetched .windows _ s grant
    · exact markFetched .macos _ s grant
  obtain ⟨t,run,trace,scope,post⟩ := fetch
  have site : d.actualEntry = a.b.child .mark := markTarget k e.located
  have arg : s.readReg64 (.gpr 0) = a.b.packet+40 := h.flags
  have pub : key = markKey os.profile a.b a.calls k := by
    unfold key
    rw [site,arg,h.sp,markKey,continuation,show os.profile.callLength = 4 by cases os <;> rfl]
    rfl
  have back : resume a.b (markCall k) = d.actualCall+4 := by
    have ret : resume a.b (markCall k) = continuation d := markResume e k
    rw [ret,continuation,show os.profile.callLength = 4 by cases os <;> rfl];rfl
  rw [pub] at trace scope
  rw [site] at run trace
  rw [← back,Elicit.ARM64.referenceValue,arg,h.flagWord e value] at post
  refine ⟨t,run,⟨k,grant,run,trace,scope⟩,?_,post⟩
  intro v alt
  exact Elicit.ARM64.counted_unique run alt

end Quic.AppFrames.ARM64
