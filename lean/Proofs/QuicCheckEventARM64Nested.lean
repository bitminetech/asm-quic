import Proofs.QuicCheckEventARM64Admit

namespace Quic.CheckEvent.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)


set_option linter.unusedSimpArgs false

variable {i j : Nat}
open Quic.CheckAddr.ARM64 (registered)

theorem nestedRun (w : Window c.d i j 8) (h : Passed c i j s) :
    ∃ t, Route c s (addressLog c.d.a i) t ∧ t.pc = atByte c.d.a.entry j+4 ∧
      Returning c (CheckAddr.word (field c i) (field c (i+8))) t := by
  have entry := admitted w h
  obtain ⟨t,run,result,ret,success⟩ := CheckAddr.ARM64.fixedRun entry
  obtain ⟨pc,live,ambient,regs⟩ := ret
  have log : CheckAddr.ARM64.fixedTrace ((registered os).publicKey w.child.nested s) =
      addressLog c.d.a i := by
    simp only [registered,w.child.callee,h.data,h.dest,h.sp];rfl
  rw [log] at run
  have path := Route.nested (c := c) w.chosen entry live run (nestedInside c i)
  let v := CheckAddr.word (field c i) (field c (i+8))
  have mem : t.mem = s.mem.write64 c.d.a.output v := by
    have eq : t.mem = s.mem.write64 (s.readReg64 .x1)
        (CheckAddr.word (s.mem.read64 (s.readReg64 .x0)) (s.mem.read64 (s.readReg64 .x0 + 8))) := result.1
    have := w.size
    rw [h.dest,h.data,eventPort,keptField h.kept (by omega),keptField h.kept (by omega)] at eq
    exact eq
  have f : Kept c t := by
    unfold Kept
    rw [mem]
    exact h.kept.trans (MemoryFrame.word _ _ _ (fun k hk =>
      .inl (member (r := c.d.a.result) (i := k) c.d.output hk)))
  have ptr : t.sp = s.sp := by
    have eq := congrArg State.sp ambient
    exact eq
  have vec : t.vregs = s.vregs := by
    have eq := congrArg State.vregs ambient
    exact eq
  have status : reg t 0 = 0 := Option.some.inj success
  refine ⟨t,path,pc.trans (by rw [w.call]),f,live,ptr.trans h.sp,vec.trans h.vec,?_,?_,?_,status,?_⟩
  · intro k lo hi
    exact (regs k (by bv_omega) (by bv_omega) (by bv_omega)).trans (h.saved k lo hi)
  · rw [mem]
    have e := frameRead (c := c) s v 0 (by decide)
    simp [atByte,base] at e
    exact e.trans h.fp
  · rw [mem]
    have e := frameRead (c := c) s v 8 (by decide)
    rw [show atByte (base c) 8 = c.d.a.sp-8 by change c.d.a.sp-16+8 = _;bv_omega] at e
    exact e.trans h.lr
  · rw [mem];exact Slot.ARM64.word_roundtrip _ _ _

end Quic.CheckEvent.ARM64
