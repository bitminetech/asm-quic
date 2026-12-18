import Proofs.QuicOnStreamWriteX86ResetGrant

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.StreamFree.Registered (subinside)

theorem reset_entry (e : Loaded load a) (k : ResetReady a s) (i : ResetInput a s) :
    Quic.StreamResetLocal.X86_64.Ready a.calls.reset (resetCall a s i) := by
  have ret : (a.b.resetBuffers os.profile).ret = StreamDrop.Registered.continuation a.calls.reset :=
    (return_sites e.link e.located e.incoming.1).2.2.1
  have g := e.geometry
  have text := k.frame.text e
  have sp := k.sp.trans (copy_sp a).symm
  have incoming := g.resetBinding e.link e.located e.incoming.1 (read := s.mem.read) (by cases os <;> exact text.wrapper)
  have resetImage := text.reset
  have dropImage := text.drop
  have freeImage := text.release
  rw [e.located.reset] at resetImage
  rw [e.located.drop] at dropImage
  rw [e.located.release] at freeImage
  have dropSite : a.calls.drop.linkedEntry = (StreamDrop.Registered.linkMap os.profile).entry :=
    e.link.drop.dest.trans (by cases os <;> rfl)
  have receiver := e.link.nested.targets e.located.drop dropSite
  have stack : os.profile.stack = 8 := by cases os <;> rfl
  refine ⟨⟨rfl,sp,k.state,k.offset,k.error,?_,k.pc.trans e.located.reset,k.live,e.link.drop,
    incoming,ret,resetImage,g.resetGeo,?_,(congrArg Prod.fst k.ambient).trans e.direction,
    ?_,?_,?_,?_,?_⟩,a.calls.nested,text.site,⟨e.link.nested,g.resetGeo.room,text.receiver⟩,
    dropImage,freeImage,?_,?_,?_,?_,text.receive,?_,?_,?_,?_⟩
  · change s.mem.readSize .q (payload a).stack = (a.b.resetBuffers os.profile).ret
    rw [copy_sp,k.link]; cases os <;> rfl
  · simp only [resetCall];rw [sp];exact g.child_aligned.trans stack
  · exact fun v h => e.executable v ⟨_,g.resetCode,h⟩
  · simp only [resetCall];rw [← e.located.drop]
    have positive : 0 < (StreamDrop.Registered.fetchImage os.profile).length := by cases os <;> decide +kernel
    exact (e.executable _ ⟨_,g.dropCode,Nat.le_refl _,Nat.lt_add_of_pos_right positive⟩).2
  · rw [← ret]
    exact (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],g.resetReturn⟩).2
  · intro v h
    rcases h with hit|ptr|err|stk
    · exact e.readable v (.inr (.inl hit))
    · exact e.readable v (.inr (.inr (Within.sub (Within.stack (r := ⟨_,8⟩) g.locator.1) ptr)))
    · exact e.readable v (.inr (.inr (Within.sub (Within.stack (r := ⟨_,8⟩) g.error.1) err)))
    · exact e.readable v (.inr (.inr (g.resetFrames.reset.stack.sub stk)))
  · intro v h
    rcases h with hit|stk
    · exact e.writable v (.inl hit)
    · exact e.writable v (.inr ((reset_writes e).sub stk))
  · intro v h
    rcases h with d|f
    · exact e.executable _ ⟨_,g.dropCode,d⟩
    · exact e.executable _ ⟨_,g.freeCode,f⟩
  · simp only [resetCall];rw [← e.located.drop]
    have positive : 0 < (StreamDropRx.Registered.fetchImage os.profile).length := by cases os <;> decide +kernel
    have delta : StreamDrop.Registered.rxDelta os.profile = 128 := by cases os <;> rfl
    rw [← delta]
    exact (e.executable _ ⟨_,g.recvCode,Nat.le_refl _,Nat.lt_add_of_pos_right positive⟩).2
  · intro v h
    rcases h with hit|ptr|stk
    · exact e.readable v (.inr (.inl hit))
    · exact e.readable v (.inr (.inr (Within.sub (Within.stack (r := ⟨_,8⟩) g.locator.1) ptr)))
    · exact e.readable v (.inr (.inr (g.resetFrames.drop.stack.sub stk)))
  · intro v h
    rcases h with hit|stk
    · exact e.writable v (.inl hit)
    · exact e.writable v (.inr ((drop_writes e).sub stk))
  · intro v h
    rcases h with d|f
    · exact e.executable _ ⟨_,g.recvCode,d⟩
    · exact e.executable _ ⟨_,g.freeCode,f⟩
  · rw [receiver.2]
    exact (e.executable _ ⟨_,g.dropCode,g.recvReturn⟩).2
  · intro v h
    rcases h with hit|ptr|stk
    · exact e.readable v (.inr (.inl hit))
    · exact e.readable v (.inr (.inr (g.resetFrames.word.stack.sub ptr)))
    · exact e.readable v (.inr (.inr (g.resetFrames.receive.stack.sub stk)))
  · intro v h
    rcases h with hit|stk
    · exact e.writable v (.inl hit)
    · exact e.writable v (.inr ((receive_writes e).sub stk))

end Quic.OnStreamWrite.X86_64
