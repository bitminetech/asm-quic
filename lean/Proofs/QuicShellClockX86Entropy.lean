import Proofs.QuicShellClockX86Continue

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model Reply destination)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellClock (Bytes)

theorem failedReadLinux {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (now unix : Word) (xs : Bytes) (n : Nat) (u : Cpu)
    (h : Filling .linux p s now unix xs u) (len : xs.length+n = 32) (pos : 0 < n)
    (code : Word) (err : code = 0 ∨ 2^64 - 4095 ≤ code.toNat) :
    Clock.Block (model .linux) p u ⟨.entropy (32-n) n,(.failure code)⟩
      (Clock.readPlan .linuxX86 p (32-n) n) (Failed .linux p s) := by
  intro cs ys post resume
  have g := e.geometry
  have room := Clock.room g (Nat.le_of_eq len) pos
  obtain ⟨t,pre,act,pc,call,dst,idx,mem⟩ := askLinux e h len pos
  refine pre.thenRun (ys := .native (some ⟨plus p.entry 131,2,[]⟩) .kernel (.entropy (32-n) n) ::
    ((Clock.checkPlan p .linuxX86) ++ ys)) ?_
  obtain ⟨early,gate⟩ := syscall131 e act pc
  have within : ∀ v, (destination .linux t .kernel).Contains v → transient .linux p v := by
    rw [dst];exact fun v hv => .inr (room.2 v hv)
  refine .invoke early gate call.ready ?_ ?_
  · exact failedPossible t .kernel code
  intro v r
  change Reply .linux p t .kernel (.failure code) v at r
  obtain ⟨after,loc⟩ := call.after g r within
  obtain ⟨z,check,hz⟩ := failedCheck e after loc code r.result err
  exact check.thenRun (resume z hz)

theorem readLinux {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (now unix : Word) (xs : Bytes) (n : Nat) (u : Cpu)
    (h : Filling .linux p s now unix xs u) (len : xs.length+n = 32) (pos : 0 < n)
    (bs : Bytes) (positive : 0 < bs.length) (fits : bs.length ≤ n) :
    Clock.Block (model .linux) p u ⟨.entropy (32-n) n,(.delivered bs)⟩
      (Clock.readPlan .linuxX86 p (32-n) n ++ Clock.nextReadPlan p .linuxX86) (Filling .linux p s now unix (xs ++ bs)) := by
  intro cs ys post resume
  have g := e.geometry
  have room := Clock.room g (Nat.le_of_eq len) pos
  obtain ⟨t,pre,act,pc,call,dst,idx,mem⟩ := askLinux e h len pos
  refine pre.thenRun (ys := .native (some ⟨plus p.entry 131,2,[]⟩) .kernel (.entropy (32-n) n) ::
    ((Clock.checkPlan p .linuxX86 ++ Clock.nextReadPlan p .linuxX86) ++ ys)) ?_
  obtain ⟨early,gate⟩ := syscall131 e act pc
  have within : ∀ v, (destination .linux t .kernel).Contains v → transient .linux p v := by
    rw [dst];exact fun v hv => .inr (room.2 v hv)
  refine .invoke early gate call.ready ?_ ?_
  · exact deliveredPossible t .kernel bs (by rw [dst];exact room.1)
      (by rw [dst];exact fits)
  intro v r
  change Reply .linux p t .kernel (.delivered bs) v at r
  obtain ⟨after,loc⟩ := call.after g r within
  have ix := (r.keep.2.1).trans idx
  obtain ⟨z,check,hz,pcz,index,same⟩ := nextCheck e after loc xs.length bs.length ix r.result positive (by omega)
  obtain ⟨first,second,data⟩ := entropyPrefix g len pos dst r (by rw [mem];exact h.data)
  apply check.thenRun
  apply resume z
  refine ⟨hz,?_,?_,?_,?_,?_⟩
  · simpa [loopPC] using pcz
  · intro _;rw [List.length_append];exact index
  · rw [same,first,mem];exact h.nowWord
  · rw [same,second,mem];exact h.unixWord
  · rw [same];exact data

end Quic.ShellTime.X86_64
