import Proofs.QuicConnTellX86ActionReady
import Proofs.QuicActionGeometry


namespace Quic.ConnTell.X86_64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamAdvance.X86_64 (bytes_address MemoryFrame)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {i : Fin 3} {s : Cpu}
    {kind : Address} {count n : Nat}

theorem AtAction.establishEntry (k : AtAction a s i) (e : Loaded l a) (z : ActionImage a)
    (data : ActionData os.profile a.b (bytes s.mem) kind count n) :
    Action.X86_64.Entry (actionOS os) (actionLoad os (a.calls (actionSite os.profile i))) (actionInput a s) := by
  have id := e.link.action i
  have g := e.geometry
  have geo := data.geometry g z.span e.located e.link e.incoming.1 i
  obtain ⟨size,offset,_,_,_⟩ := k.words g data
  have f := k.frame
  have key := k.key e data
  have arg := g.frameRead (argFits _) (by decide)
  refine ⟨?_,k.live,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases os <;> exact id
  · rw [actionBase e];exact k.pc
  · rw [key];cases os <;> exact geo
  · rw [actionBase e]
    intro j hj
    have hit := Action.Registered.addressIn z.span.valid (i := j) hj
    have eq := f.outside _ (z.span.protectedData _ hit)
    have same := congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans
      (eq.trans (bytes_address a.initial.mem _)))
    exact ⟨same.trans (z.image j hj).1,(z.image j hj).2⟩
  · rw [actionTarget];exact k.link
  · rw [actionTarget]
    have h := e.located.resume e.link e.incoming.1 g (actionSite os.profile i)
    exact (e.executable _ (submem h ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (Nat.succ_pos 3)⟩)).2
  · change canonical (Action.Registered.address s.regs.rsp 8) = true
    have eq : Action.Registered.address s.regs.rsp 8 = a.b.fp os.profile := by
      rw [k.sp,Action.Registered.address,childSP,show BitVec.ofNat 64 os.profile.stack = 8 by cases os <;> rfl]
      bv_omega
    rw [eq]
    have h := g.frameRead (d := 0) (w := 8) (by cases os <;> decide) (by decide)
    have h : HeapFree.Registered.inside (a.b.stack os.profile) (a.b.fp os.profile) 8 := by simpa [cell] using h
    exact (e.readable _ (.inr (.inr (.inr (.inr (submem h
      ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (Nat.succ_pos 7)⟩)))))).2
  · change s.regs.rsp.toNat % 16 = 8
    rw [k.sp];cases os <;> exact g.nested_aligned
  · change s.mem.readSize .q (Action.Registered.address s.regs.rdi 8) = _
    rw [k.actions];exact offset
  · change (s.mem.readSize .q s.regs.rdi).toNat = _
    rw [k.actions];exact size
  · rw [key]
    intro r hr v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact e.readable v (.inr (.inr (.inr (.inl hv))))
    · exact e.readable v (.inr (.inr (.inr (.inr (submem arg hv)))))
    · have profile : (actionOS os).profile.stack = os.profile.stack := by cases os <;> rfl
      unfold Action.Registered.Public.stackRegion at hv
      rw [profile] at hv
      exact e.readable v (.inr (.inr (.inr (.inr (submem g.childStack hv)))))
  · rw [key]
    intro r hr v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact e.writable v (.inr (.inl hv))
    · exact e.writable v (.inr (.inr (submem (g.frameWord (outFits _) (by decide)) hv)))

end Quic.ConnTell.X86_64
