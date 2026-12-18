import Proofs.QuicOnResetStreamX86Args


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.StreamFree.Registered (subinside)

theorem dropReady (e : Loaded load a) (lease : DropLease a)
    (k : Dropping a s) (q : InputAt a s) :
    Quic.StreamDropRx.X86_64.Loaded (dropCall a s q).caller (dropCall a s q) := by
  obtain ⟨acc,incoming⟩ := dropFacts e lease k
  have coords := dropCoords e k q
  have back := dropReturn e.located e.link e.incoming.1
  have dir : s.flags.df = false := (congrArg Prod.fst k.ambient).trans e.direction
  have aligned : s.regs.rsp.toNat % 16 = 8 := by
    rw [k.sp,e.geometry.child_aligned]; cases os <;> rfl
  have can : canonical (StreamDropRx.Registered.continuation a.calls.drop) = true := by
    rw [← back]
    exact (e.executable _ ⟨_,List.mem_cons_self,dropInside e.geometry⟩).2
  have g := e.geometry
  have geom := dropGeometry g
  have executable : ∀ v, ((a.b.drop os.profile).code os.profile).Contains v ∨
      ((a.b.drop os.profile).callee os.profile).Contains v → a.executable v ∧ canonical v = true := by
    intro v h
    apply e.executable
    rcases h with code|heap
    · exact ⟨_,by simp [Buffers.images],code⟩
    · exact ⟨_,by simp [Buffers.images],heap⟩
  have readable : ∀ v, (a.b.drop os.profile).stateRegion.Contains v ∨
      (a.b.drop os.profile).offsetRegion.Contains v ∨
      ((a.b.drop os.profile).stackRead os.profile).Contains v → a.readable v ∧ canonical v = true := by
    intro v h
    apply e.readable
    rcases h with arena|out|stack
    · exact .inr (.inl arena)
    · exact .inr (.inr (.inr (submem g.answerWords.2.1 out)))
    · exact .inr (.inr (.inl (submem g.dropRead stack)))
  have writable : ∀ v, (a.b.drop os.profile).stateRegion.Contains v ∨
      ((a.b.drop os.profile).stackWrite os.profile).Contains v → a.writable v ∧ canonical v = true := by
    intro v h
    apply e.writable
    rcases h with arena|stack
    · exact .inr (.inl arena)
    · exact .inr (.inr (submem g.innerScratch (submem g.dropWrite stack)))
  cases os
  all_goals
    refine ⟨rfl,k.pc.trans e.located.drop,k.live,e.link.release,?_,?_,acc.wrapperImage,
      acc.calleeImage,?_,aligned,dir,?_,can,?_,?_⟩
    · rw [coords]; exact incoming
    · rw [coords]; exact back
    · rw [coords]; exact geom
    · rw [coords]; exact executable
    · rw [coords]; exact readable
    · rw [coords]; exact writable

end Quic.OnResetStream.X86_64
