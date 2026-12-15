import Proofs.QuicCheckEventX86_64Admit

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false

variable {i j : Nat}
open Quic.CheckAddr.X86_64 (registered ambient nonvolatile)

theorem nestedRun (w : Window c.d i j 9) (h : Passed c i j s) :
    ∃ t, Route c s (addressLog c.d.a i) t ∧ t.rip = atByte c.d.a.entry j+5 ∧
      Returning c (CheckAddr.word (field c i) (field c (i+8))) t := by
  let entry := admitted w h
  obtain ⟨t,run,result,ret,success⟩ := CheckAddr.X86_64.fixedRun entry
  obtain ⟨pc,sp,live,saved,amb⟩ := ret
  have log : CheckAddr.X86_64.fixedTrace ((registered os).publicKey w.child.nested s) =
      addressLog c.d.a i := by
    simp only [registered,w.child.callee,h.data,h.dest,h.sp];rfl
  rw [log] at run
  have path := Route.nested (c := c) w.chosen entry rfl rfl rfl run (nestedInside c i)
  let v := CheckAddr.word (field c i) (field c (i+8))
  have mem : t.mem = s.mem.writeSize .q c.d.a.output v := by
    have eq : t.mem = s.mem.writeSize .q s.regs.rsi
        (CheckAddr.word (s.mem.readSize .q s.regs.rdi) (s.mem.readSize .q (s.regs.rdi + 8))) := result.1
    have := w.size
    rw [h.dest,h.data,eventPort,keptField h.kept (by omega),keptField h.kept (by omega)] at eq
    exact eq
  have f : Kept c t := by
    unfold Kept
    rw [mem]
    exact h.kept.trans (MemoryFrame.word _ _ _ (fun k hk =>
      .inl (member (r := c.d.a.result) (i := k) c.d.output hk)))
  have status : t.regs.rax = 0 := Option.some.inj success
  simp only [nonvolatile,ambient,Prod.mk.injEq] at saved amb
  refine ⟨t,path,pc.trans (by rw [w.call]),f,live,?_,?_,?_,amb.2.2.2.2.2.trans h.direction,status,?_⟩
  · rw [sp,h.sp];bv_omega
  · apply Eq.trans _ h.amb
    simp only [HeapFree.X86_64.ambient,Prod.mk.injEq]
    exact ⟨amb.2.2.2.2.2,amb.1,amb.2.1,amb.2.2.1,amb.2.2.2.1,amb.2.2.2.2.1⟩
  · intro k hk
    apply Eq.trans _ (h.saved k hk)
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl
    · exact saved.1
    · exact saved.2.1
    · exact saved.2.2.1
    · exact saved.2.2.2.1
    · exact saved.2.2.2.2.1
    · exact saved.2.2.2.2.2
  · rw [mem];exact Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _

end Quic.CheckEvent.X86_64
