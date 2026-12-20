import Proofs.QuicElicitX86Baseline
import Expected.QuicAppFramesX86MarkCall
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86MarkGrant

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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
variable {ring : Load os.profile}

variable {m : Bytes} {k : Control} {initial : UInt64}

structure MarkPost (s t : Cpu) (dest addr word : Address) : Prop where
  pc : t.rip = dest
  regs : t.regs = { s.regs with rax := 0, rsp := s.regs.rsp+8 }
  live : t.ms = none
  ambient : Elicit.X86_64.ambient t = Elicit.X86_64.ambient s
  store : t.mem = s.mem.writeSize .q addr word
  flags : ∀ i < 8, t.mem.read (addr + BitVec.ofNat 64 i) = AddRef.littleEndianByte word i

open Quic.Elicit.X86_64 (registered)

theorem markFetched (o : Elicit.X86_64.OS) (d : Load o.profile)
    (s : Cpu) (grant : (registered o).admitted d s) :
    ∃ t : Cpu, Elicit.X86_64.runFetched d.actualEntry s 3 = some t ∧
      Elicit.Registered.trace o.profile ((registered o).publicKey d s) = Elicit.X86_64.modeledTrace s ∧
      Elicit.Registered.Footprint o.profile ((registered o).publicKey d s) ∧
      MarkPost s t (d.actualCall+5) (s.regs.rdi) ((registered o).word s) := by
  have eq : Quic.Baseline.Equal (registered o).Requirements := by
    cases o
    · exact Elicit.X86_64.linux_equal
    · exact Elicit.X86_64.windows_equal
    · exact Elicit.X86_64.macos_equal
  let m := registered o
  have exec : m.Execution := eq.terminationAndBounds
  obtain ⟨t,run⟩ := exec.1 d s grant
  have bounds : m.All (fun l s _ => Elicit.Registered.Footprint o.profile
      (m.publicKey l s)) := eq.memoryBounds
  have abi : m.All m.returned := eq.callingConvention.2
  have output : m.All (fun _ s t => m.Output s t) := eq.referenceOutput
  obtain ⟨store,_,bytes⟩ := output d s _ t grant run
  obtain ⟨pc,regs,live,ambient⟩ := abi d s _ t grant run
  exact ⟨t,run.1,run.2,bounds d s _ t grant run,pc,regs,live,ambient,
    store,fun i hi => Option.some.inj (bytes i hi)⟩

theorem AtMark.run (h : AtMark a m k s) (e : Loaded l a) (z : MarkImage a)
    (rest : Children Cpu) (value : Quic.StreamFree.Registered.wordAt m (a.b.packet+40) = initial.toBitVec) :
    ∃ t, markRun a.b s t ∧ (markChildren a rest).witness .mark s t (.inl (markLog os.profile a.b a.calls k)) ∧
      (∀ v, markRun a.b s v → t = v) ∧
      MarkPost s t (resume a.b (markCall k)) (a.b.packet+40) (Elicit.mark initial.toBitVec) := by
  have grant := h.granted e z
  let d := a.calls (markSite os.profile k)
  let key : Quic.Put24.Contract.Public :=
    ⟨d.actualEntry,s.regs.rdi,s.regs.rdi,s.regs.rsp,d.actualCall+5⟩
  have fetch : ∃ t : Cpu, Elicit.X86_64.runFetched d.actualEntry s 3 = some t ∧
      Elicit.Registered.trace os.profile key = Elicit.X86_64.modeledTrace s ∧
      Elicit.Registered.Footprint os.profile key ∧
      MarkPost s t (d.actualCall+5) (s.regs.rdi) (Elicit.X86_64.referenceValue s) := by
    cases os
    · exact markFetched .linux _ s grant
    · exact markFetched .macos _ s grant
    · exact markFetched .windows _ s grant
  obtain ⟨t,run,trace,scope,post⟩ := fetch
  have site : d.actualEntry = a.b.child .mark := markTarget k e.located
  have arg : s.regs.rdi = a.b.packet+40 := h.flags
  have pub : key = markKey os.profile a.b a.calls k := by
    unfold key
    rw [site,arg,h.sp,markKey,continuation,show os.profile.callLength = 5 by cases os <;> rfl]
    rfl
  have back : resume a.b (markCall k) = d.actualCall+5 := by
    have ret : resume a.b (markCall k) = continuation d := markResume e k
    rw [ret,continuation,show os.profile.callLength = 5 by cases os <;> rfl];rfl
  rw [pub] at trace scope
  rw [site] at run
  rw [← back,Elicit.X86_64.referenceValue,arg,h.flagWord e value] at post
  refine ⟨t,run,⟨k,grant,run,trace,scope⟩,?_,post⟩
  intro v alt
  exact Option.some.inj (run.symm.trans alt)

end Quic.AppFrames.X86_64
