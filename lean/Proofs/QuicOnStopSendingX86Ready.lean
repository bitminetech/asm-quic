import Proofs.QuicOnStopSendingX86Args


namespace Quic.OnStopSending.X86_64

open X86
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem dropReady (e : Loaded load a) (lease : DropLease a)
    (k : Dropping a s) (q : InputAt a s) :
    Quic.StreamDrop.X86_64.Ready (dropCall a s q).caller (dropCall a s q) := by
  obtain ⟨acc,incoming,setup⟩ := dropFacts e lease k
  have coords := dropCoords e k q
  have back := dropReturn e.located e.link e.incoming.1
  have dir : s.flags.df = false := (congrArg Prod.fst k.ambient).trans e.direction
  have aligned : s.regs.rsp.toNat % 16 = 8 := by
    rw [k.sp,e.geometry.child_aligned]; cases os <;> rfl
  have can : canonical (StreamDrop.Registered.continuation a.calls.drop) = true := by
    rw [← back]
    exact (e.executable _ ⟨_,List.mem_cons_self,dropInside e.geometry⟩).2
  cases os
  all_goals
    refine ⟨⟨rfl,k.pc.trans e.located.drop,k.live,e.link.release,?_,?_,acc.wrapperImage,
      acc.calleeImage,?_,aligned,dir,?_,acc.canonicalReceive,can,?_,?_⟩,
      ⟨a.calls.receive,?_,acc.rxReceiverCode,?_,acc.rxCanonicalReturn,?_,?_⟩,?_⟩
    · rw [coords]; exact incoming
    · rw [coords]; exact back
    · rw [coords]; exact acc.layout
    · rw [coords]; exact acc.codeExecutable
    · rw [coords]; exact acc.readable
    · rw [coords]; exact acc.writable
    · rw [coords]; exact acc.dispatch
    · rw [coords]; exact acc.rxCodeExecutable
    · rw [coords]; exact acc.rxReadable
    · rw [coords]; exact acc.rxWritable
    · rw [coords]; exact setup

end Quic.OnStopSending.X86_64
