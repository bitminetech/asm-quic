import Proofs.QuicShellClockRISCV64Continue
import Proofs.QuicShellClockFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.ClockProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}



open Quic.ShellClock (Bytes)

theorem failedReadLinux (e : Loaded c l p s)
    (now unix : Word) (xs : Bytes) (n : Nat) (u : RAMMachine)
    (h : Filling c p s now unix xs u) (len : xs.length+n = 32) (pos : 0 < n)
    (code : Word) (err : code = 0 ∨ 2^64 - 4095 ≤ code.toNat) :
    Clock.Block (model c) p u ⟨.entropy (32-n) n,(.failure code)⟩
      (Clock.readPlan .linuxRV p (32-n) n) (fun z => At c p s z 13 152) := by
  intro cs ys post resume
  have g := e.geometry
  have room := Clock.room g (Nat.le_of_eq len) pos
  obtain ⟨t,pre,f,ready,num,dst,arg,idx,mem⟩ := askLinux e h len pos
  refine pre.thenRun (ys := .native (some ⟨plus p.entry 136,4,[]⟩) .kernel (.entropy (32-n) n) ::
    ((Clock.checkPlan p .linuxRV) ++ ys)) ?_
  have gate := syscall e f.stable f.pc (by decide)
  have early := localPC e (by decide) f.pc
  have within : ∀ v, (dest t).Contains v → (p.buffer .clock).Contains v := by
    rw [dst];exact room.2
  refine .invoke early gate ready ?_ ?_
  · exact failedPossible f.pc code
  intro v r
  change Reply c p t (.failure code) v at r
  obtain ⟨after,⟨x,hx,eq⟩,keep⟩ := replyState e f r (fun _ => within)
  change x = code at eq
  subst x
  obtain ⟨z,check,hz⟩ := failedCheck e after code hx err
  exact check.thenRun (resume z hz)

theorem readLinux (e : Loaded c l p s)
    (now unix : Word) (xs : Bytes) (n : Nat) (u : RAMMachine)
    (h : Filling c p s now unix xs u) (len : xs.length+n = 32) (pos : 0 < n)
    (bs : Bytes) (positive : 0 < bs.length) (fits : bs.length ≤ n) :
    Clock.Block (model c) p u ⟨.entropy (32-n) n,(.delivered bs)⟩
      (Clock.readPlan .linuxRV p (32-n) n ++ Clock.nextReadPlan p .linuxRV) (Filling c p s now unix (xs ++ bs)) := by
  intro cs ys post resume
  have g := e.geometry
  have room := Clock.room g (Nat.le_of_eq len) pos
  obtain ⟨t,pre,f,ready,num,dst,arg,idx,mem⟩ := askLinux e h len pos
  refine pre.thenRun (ys := .native (some ⟨plus p.entry 136,4,[]⟩) .kernel (.entropy (32-n) n) ::
    ((Clock.checkPlan p .linuxRV ++ Clock.nextReadPlan p .linuxRV) ++ ys)) ?_
  have gate := syscall e f.stable f.pc (by decide)
  have early := localPC e (by decide) f.pc
  have within : ∀ v, (dest t).Contains v → (p.buffer .clock).Contains v := by
    rw [dst];exact room.2
  refine .invoke early gate ready ?_ ?_
  · exact deliveredPossible e f.pc bs num (by rw [dst];exact room.1)
      (by rw [dst];exact fits) within
  intro v r
  change Reply c p t (.delivered bs) v at r
  obtain ⟨after,⟨x,hx,eq⟩,keep⟩ := replyState e f r (fun _ => within)
  change x = BitVec.ofNat 64 bs.length at eq
  subst x

  have ix := (keep .x18 (by decide) (by decide) (by decide)).trans idx
  have pt := (keep .x9 (by decide) (by decide) (by decide)).trans arg
  obtain ⟨z,check,hz,ptr,index,same⟩ := nextCheck e after pt xs.length bs.length ix hx positive (by omega)
  obtain ⟨first,second,data⟩ := entropyPrefix e len pos num dst r f.stable (by rw [mem];exact h.data)
  apply check.thenRun
  apply resume z
  rw [← List.length_append] at index
  refine ⟨hz,ptr,index,?_,?_,?_⟩
  · exact (wordCongr (t := z) (s := v) (fun _ _ => by rw [same])).trans
      (first.trans ((wordCongr (t := t) (s := u) (fun _ _ => by rw [mem])).trans h.nowWord))
  · exact (wordCongr (t := z) (s := v) (fun _ _ => by rw [same])).trans
      (second.trans ((wordCongr (t := t) (s := u) (fun _ _ => by rw [mem])).trans h.unixWord))
  · rw [same];exact data

end Quic.ShellTime.RISCV64.ClockProof
