import Proofs.QuicShellClockX86Full

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model destination Reply)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def MacFirst (p : Key) (s : Cpu) (now : Word) (t : Cpu) :=
  Active .macos p s t ∧ t.rip = plus p.entry 32 ∧
  BitVec.ofNat 64 ((t.regs.rax).toNat / 1000) = now

def MacSecond (p : Key) (s : Cpu) (now unix : Word) (t : Cpu) :=
  Active .macos p s t ∧ t.rip = plus p.entry 60 ∧
  t.mem.readSize .q p.arg = now ∧ BitVec.ofNat 64 ((t.regs.rax).toNat / 1000000000) = unix

theorem mono_macos {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (sample : Monotonic .macos) :
    Clock.Block (model .macos) p s ⟨.monotonic,sample.answer⟩
      (Clock.beginPlan p .macosX86 ++ Clock.monoPlan p .macosX86 ++ Clock.monoTestPlan p .macosX86)
      (Clock.check (model .macos) (Failed .macos p s) (MacFirst p s) sample.read) := by
  intro cs ys post resume
  have g := e.geometry
  obtain ⟨u,init,h,initPC,arg,_⟩ := setup_macos e
  obtain ⟨v,t,pre,xfer,dst,mem⟩ := request_macos_0 e h initPC arg
  have within : ∀ x, (destination .macos t .first).Contains x → transient .macos p x := by
    rw [dst]
    exact fun x hx => False.elim (Nat.not_lt_zero _ hx.2)
  refine (init.append pre).thenRun (ys := .native none .first .monotonic ::
    (Clock.monoTestPlan p .macosX86 ++ ys)) ?_
  cases sample with
  | macos n =>
    refine .invoke xfer.early xfer.gate xfer.call.ready ?_ ?_
    · exact macTimePossible t n
    intro z r
    change Reply .macos p t .first (.word n) z at r
    obtain ⟨act,loc⟩ := xfer.call.after g r within
    have result : z.regs.rax = n := r.result.resolve_left (by decide)
    by_cases zero : n = 0
    · obtain ⟨w,check,hw,pos,_,_⟩ := test_macos_0_error e act loc (result.trans zero)
      apply check.thenRun
      apply resume w
      rw [Monotonic.read,if_pos zero]
      exact ⟨hw,pos⟩
    · obtain ⟨w,check,hw,pos,same,value⟩ := test_macos_0_success e act loc (fun hz => zero (result.symm.trans hz))
      apply check.thenRun
      apply resume w
      rw [Monotonic.read,if_neg zero]
      refine ⟨hw,pos,?_⟩
      rw [value,result]

theorem wall_macos {l : Load .macosX86} (e : Loaded .clock .macos l p s) (now : Word) (h : Active .macos p s u)
    (initPC : u.rip = plus p.entry 45) (kept : u.mem.readSize .q p.arg = now)
    (sample : Wall .macos) :
    Clock.Block (model .macos) p u ⟨.wall,sample.answer⟩
      ([cpu .clock .macosX86 p 45 5 .none,cpu .clock .macosX86 p 50 5 .pushReturn] ++ Clock.wallPlan p .macosX86 ++ Clock.wallTestPlan p .macosX86)
      (Clock.check (model .macos) (Failed .macos p s) (MacSecond p s now) sample.read) := by
  intro cs ys post resume
  have g := e.geometry
  obtain ⟨v,t,pre,xfer,dst,mem⟩ := request_macos_1 e h initPC
  have within : ∀ x, (destination .macos t .first).Contains x → transient .macos p x := by
    rw [dst]
    exact fun x hx => False.elim (Nat.not_lt_zero _ hx.2)
  refine pre.thenRun (ys := .native none .first .wall ::
    (Clock.wallTestPlan p .macosX86 ++ ys)) ?_
  cases sample with
  | macos n =>
    refine .invoke xfer.early xfer.gate xfer.call.ready ?_ ?_
    · exact macTimePossible t n
    intro z r
    change Reply .macos p t .first (.word n) z at r
    obtain ⟨act,loc⟩ := xfer.call.after g r within
    have header : z.mem.readSize .q p.arg = now := by
      have before := (areaKeeps g xfer.frame).1
      refine (MemoryFrame.read64 (replyFrame r) _ ?_).trans (before.trans (by rw [mem];exact kept))
      intro i hi bad
      apply g.apart _ (Clock.inBuffer g (i := i) (by omega))
      rcases bad with hit | hit
      · exact hit.2.1
      · have inside := Clock.touchedInside r.written hit
        rw [dst] at inside
        exact False.elim (Nat.not_lt_zero _ inside.2)
    have result : z.regs.rax = n := r.result.resolve_left (by decide)
    by_cases zero : n = 0
    · obtain ⟨w,check,hw,pos,_,_⟩ := test_macos_1_error e act loc (result.trans zero)
      apply check.thenRun
      apply resume w
      rw [Wall.read,if_pos zero]
      exact ⟨hw,pos⟩
    · obtain ⟨w,check,hw,pos,same,value⟩ := test_macos_1_success e act loc (fun hz => zero (result.symm.trans hz))
      apply check.thenRun
      apply resume w
      rw [Wall.read,if_neg zero]
      refine ⟨hw,pos,by rw [same];exact header,?_⟩
      rw [value,result]

def WinFirst (p : Key) (s : Cpu) (now : Word) (t : Cpu) :=
  Active .windows p s t ∧ t.rip = plus p.entry 25 ∧ t.mem.readSize .q p.arg = now

def WinSecond (p : Key) (s : Cpu) (now unix : Word) (t : Cpu) :=
  Active .windows p s t ∧ t.rip = plus p.entry 35 ∧
  t.mem.readSize .q p.arg = now ∧ ∃ ft : Word, t.mem.readSize .q (Clock.scratch .windowsX86 p) = ft ∧
    epoch ≤ ft.toNat ∧ BitVec.ofNat 64 ((ft.toNat - epoch) / 10000000) = unix

theorem wall_windows {l : Load .windowsX86} (e : Loaded .clock .windows l p s) (now : Word) (h : Active .windows p s u)
    (initPC : u.rip = plus p.entry 25) (kept : u.mem.readSize .q p.arg = now)
    (sample : Wall .windows) :
    Clock.Block (model .windows) p u ⟨.wall,sample.answer⟩
      ([cpu .clock .windowsX86 p 25 5 .none,cpu .clock .windowsX86 p 30 5 .pushReturn] ++ Clock.wallPlan p .windowsX86 ++ Clock.wallTestPlan p .windowsX86)
      (Clock.check (model .windows) (Failed .windows p s) (WinSecond p s now) sample.read) := by
  intro cs ys post resume
  have g := e.geometry
  obtain ⟨v,t,pre,xfer,dst,mem⟩ := request_windows_1 e h initPC
  have within : ∀ x, (destination .windows t .first).Contains x → transient .windows p x := by
    rw [dst]
    exact (winRoom g).2.2
  refine pre.thenRun (ys := .native none .first .wall ::
    (Clock.wallTestPlan p .windowsX86 ++ ys)) ?_
  cases sample with
  | windows n bound =>
    refine .invoke xfer.early xfer.gate xfer.call.ready ?_ ?_
    · exact fileTimePossible t n (by rw [dst];exact (winRoom g).2.1)
    intro z r
    change Reply .windows p t .first (.word n) z at r
    obtain ⟨act,loc⟩ := xfer.call.after g r within
    have header : z.mem.readSize .q p.arg = now := by
      have before := (areaKeeps g xfer.frame).1
      refine (MemoryFrame.read64 (replyFrame r) _ ?_).trans (before.trans (by rw [mem];exact kept))
      intro i hi bad
      apply g.apart _ (Clock.inBuffer g (i := i) (by omega))
      rcases bad with hit | hit
      · exact hit.2.1
      · have inside := Clock.touchedInside r.written hit
        rw [dst] at inside
        have room := (winRoom g).1
        exact ⟨Nat.le_trans room.1 inside.1,Nat.lt_of_lt_of_le inside.2 room.2⟩
    have written : z.mem.readSize .q (destination .windows t .first).base = n := r.written rfl
    rw [dst] at written
    exact resume z ⟨act,loc,header,n,written,bound,rfl⟩

end Quic.ShellTime.X86_64
