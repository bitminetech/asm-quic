import Proofs.QuicShellClockX86Request

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellClock (Bytes)
open ClockProof (engine model Reply destination)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem entropy_macos_success {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (now unix : Word) (xs : Bytes) (n : Nat) (u : Cpu) (h : Filling .macos p s now unix xs u)
    (len : xs.length+n = 32) (_ : 0 < n) (start : platform .macosX86 ≠ .linux → xs = [])
    (bs : Bytes) (_ : 0 < bs.length) (fits : bs.length ≤ n) (full : bs.length < n → platform .macosX86 = .linux) :
    Clock.Block (model .macos) p u ⟨.entropy (32-n) n,.delivered bs⟩
      (Clock.readPlan .macosX86 p (32-n) n ++ Clock.nextReadPlan p .macosX86)
      (Filling .macos p s now unix (xs ++ bs)) := by
  have first := start (by decide)
  subst xs
  have size : n = 32 := by simpa using len
  subst n
  intro cs ys post resume
  have g := e.geometry
  have init : u.rip = plus p.entry 74 := by simpa [loopPC] using h.pc
  obtain ⟨v,t,pre,transfer,dst,mem⟩ := request_macos_2 e h.toActive init
  have room := Clock.room g (i := 0) (n := 32) (by decide) (by decide)
  have within : ∀ x, (destination .macos t .second).Contains x → transient .macos p x := by
    rw [dst];exact fun x hit => .inr (room.2 x hit)
  refine pre.thenRun (ys := .native none .second (.entropy 0 32) :: (Clock.checkPlan p .macosX86 ++ ys)) ?_
  refine .invoke transfer.early transfer.gate transfer.call.ready ?_ ?_
  · exact deliveredPossible t .second bs (by rw [dst];exact room.1) (by rw [dst];exact fits)
  intro z r
  change Reply .macos p t .second (.delivered bs) z at r
  obtain ⟨act,loc⟩ := transfer.call.after g r within
  have status : (z.regs.rax).setWidth 32 = 0#32 := r.result
  obtain ⟨w,check,hw,pcw,same,_⟩ := test_macos_2_success e act loc status
  have size : bs.length = 32 :=
    Nat.le_antisymm fits (Nat.le_of_not_gt (fun short => (by decide : platform .macosX86 ≠ .linux) (full short)))
  have saved := areaKeeps g transfer.frame
  obtain ⟨left,right,data⟩ := entropyPrefix (xs := []) (n := 32) g rfl (by decide) dst r
    (by intro i hi;cases hi)
  apply check.thenRun
  apply resume w
  refine ⟨hw,?_,(by intro no;cases no),?_,?_,?_⟩
  · simpa [completePC,size] using pcw
  · rw [same,left,saved.1,mem];exact h.nowWord
  · rw [same,right,saved.2,mem];exact h.unixWord
  · rw [same];exact data

theorem entropy_macos_error {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (now unix : Word) (xs : Bytes) (n : Nat) (u : Cpu) (h : Filling .macos p s now unix xs u)
    (len : xs.length+n = 32) (_ : 0 < n) (start : platform .macosX86 ≠ .linux → xs = [])
    (code : Word) (err : code.setWidth 32 = -1) :
    Clock.Block (model .macos) p u ⟨.entropy (32-n) n,.failure code⟩
      (Clock.readPlan .macosX86 p (32-n) n)
      (Failed .macos p s) := by
  have first := start (by decide)
  subst xs
  have size : n = 32 := by simpa using len
  subst n
  intro cs ys post resume
  have g := e.geometry
  have init : u.rip = plus p.entry 74 := by simpa [loopPC] using h.pc
  obtain ⟨v,t,pre,transfer,dst,mem⟩ := request_macos_2 e h.toActive init
  have room := Clock.room g (i := 0) (n := 32) (by decide) (by decide)
  have within : ∀ x, (destination .macos t .second).Contains x → transient .macos p x := by
    rw [dst];exact fun x hit => .inr (room.2 x hit)
  refine pre.thenRun (ys := .native none .second (.entropy 0 32) :: (Clock.checkPlan p .macosX86 ++ ys)) ?_
  refine .invoke transfer.early transfer.gate transfer.call.ready ?_ ?_
  · exact failedPossible t .second code
  intro z r
  change Reply .macos p t .second (.failure code) z at r
  obtain ⟨act,loc⟩ := transfer.call.after g r within
  have status : (z.regs.rax).setWidth 32 ≠ 0#32 := by
    have eq : (z.regs.rax).setWidth 32 = code.setWidth 32 := r.result
    rw [eq]
    rw [err];decide
  obtain ⟨w,check,hw,pcw,same,_⟩ := test_macos_2_error e act loc status
  exact check.thenRun (resume w ⟨hw,pcw⟩)

theorem entropy_windows_success {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (now unix : Word) (xs : Bytes) (n : Nat) (u : Cpu) (h : Filling .windows p s now unix xs u)
    (len : xs.length+n = 32) (_ : 0 < n) (start : platform .windowsX86 ≠ .linux → xs = [])
    (bs : Bytes) (_ : 0 < bs.length) (fits : bs.length ≤ n) (full : bs.length < n → platform .windowsX86 = .linux) :
    Clock.Block (model .windows) p u ⟨.entropy (32-n) n,.delivered bs⟩
      (Clock.readPlan .windowsX86 p (32-n) n ++ Clock.nextReadPlan p .windowsX86)
      (Filling .windows p s now unix (xs ++ bs)) := by
  have first := start (by decide)
  subst xs
  have size : n = 32 := by simpa using len
  subst n
  intro cs ys post resume
  have g := e.geometry
  have init : u.rip = plus p.entry 67 := by simpa [loopPC] using h.pc
  obtain ⟨v,t,pre,transfer,dst,mem⟩ := request_windows_2 e h.toActive init
  have room := Clock.room g (i := 0) (n := 32) (by decide) (by decide)
  have within : ∀ x, (destination .windows t .second).Contains x → transient .windows p x := by
    rw [dst];exact fun x hit => .inr (room.2 x hit)
  refine pre.thenRun (ys := .native none .second (.entropy 0 32) :: (Clock.checkPlan p .windowsX86 ++ ys)) ?_
  refine .invoke transfer.early transfer.gate transfer.call.ready ?_ ?_
  · exact deliveredPossible t .second bs (by rw [dst];exact room.1) (by rw [dst];exact fits)
  intro z r
  change Reply .windows p t .second (.delivered bs) z at r
  obtain ⟨act,loc⟩ := transfer.call.after g r within
  have status : (z.regs.rax).setWidth 32 = 0#32 := r.result
  obtain ⟨w,check,hw,pcw,same,_⟩ := test_windows_2_success e act loc status
  have size : bs.length = 32 :=
    Nat.le_antisymm fits (Nat.le_of_not_gt (fun short => (by decide : platform .windowsX86 ≠ .linux) (full short)))
  have saved := areaKeeps g transfer.frame
  obtain ⟨left,right,data⟩ := entropyPrefix (xs := []) (n := 32) g rfl (by decide) dst r
    (by intro i hi;cases hi)
  apply check.thenRun
  apply resume w
  refine ⟨hw,?_,(by intro no;cases no),?_,?_,?_⟩
  · simpa [completePC,size] using pcw
  · rw [same,left,saved.1,mem];exact h.nowWord
  · rw [same,right,saved.2,mem];exact h.unixWord
  · rw [same];exact data

theorem entropy_windows_error {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (now unix : Word) (xs : Bytes) (n : Nat) (u : Cpu) (h : Filling .windows p s now unix xs u)
    (len : xs.length+n = 32) (_ : 0 < n) (start : platform .windowsX86 ≠ .linux → xs = [])
    (code : Word) (err : code.setWidth 32 ≠ 0) :
    Clock.Block (model .windows) p u ⟨.entropy (32-n) n,.failure code⟩
      (Clock.readPlan .windowsX86 p (32-n) n)
      (Failed .windows p s) := by
  have first := start (by decide)
  subst xs
  have size : n = 32 := by simpa using len
  subst n
  intro cs ys post resume
  have g := e.geometry
  have init : u.rip = plus p.entry 67 := by simpa [loopPC] using h.pc
  obtain ⟨v,t,pre,transfer,dst,mem⟩ := request_windows_2 e h.toActive init
  have room := Clock.room g (i := 0) (n := 32) (by decide) (by decide)
  have within : ∀ x, (destination .windows t .second).Contains x → transient .windows p x := by
    rw [dst];exact fun x hit => .inr (room.2 x hit)
  refine pre.thenRun (ys := .native none .second (.entropy 0 32) :: (Clock.checkPlan p .windowsX86 ++ ys)) ?_
  refine .invoke transfer.early transfer.gate transfer.call.ready ?_ ?_
  · exact failedPossible t .second code
  intro z r
  change Reply .windows p t .second (.failure code) z at r
  obtain ⟨act,loc⟩ := transfer.call.after g r within
  have status : (z.regs.rax).setWidth 32 ≠ 0#32 := by
    have eq : (z.regs.rax).setWidth 32 = code.setWidth 32 := r.result
    rw [eq]
    exact err
  obtain ⟨w,check,hw,pcw,same,_⟩ := test_windows_2_error e act loc status
  exact check.thenRun (resume w ⟨hw,pcw⟩)

end Quic.ShellTime.X86_64
