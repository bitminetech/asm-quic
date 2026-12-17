import Proofs.QuicShellSockaddrRISCV64
import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Address
import Proofs.QuicShellWaitFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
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




open Quic.ShellWait (delay)




open Quic.ShellWait (Resources)




open Quic.ShellSockaddr.RISCV64 (read patch patchLookup patchOutside)





theorem keepTime {us : Nat} (h : Timeout c us t) {d : Nat} (hi : d+4 ≤ 144) (v : Word) :
    Timeout c us (four t (plus c.stack d) v) := by
  constructor
  · intro i bi
    rw [fourAway _ _ _ _ ?_]
    · exact h.1 i bi
    intro j bj
    simpa only [plus,BitVec.ofNat_add,BitVec.add_assoc] using
      apart c.stack (i := 144 + i) (j := d+j) (by omega) (by omega) (by omega)
  · intro i bi
    rw [fourAway _ _ _ _ ?_]
    · exact h.2 i bi
    intro j bj
    simpa only [plus,BitVec.ofNat_add,BitVec.add_assoc] using
      apart c.stack (i := 152 + i) (j := d+j) (by omega) (by omega) (by omega)

theorem emit (e : Loaded c l p s) {w : Resources} (input : Wait.Inputs (model c) p s w)
    {us i : Nat} (h : Loop c p s w us i 148 u) (lt : i < w.sockets.length)
    (data : u.regs.get? .x5 = some w.sockets[i]) (addr : u.regs.get? .x6 = some (vrow p i)) :
    ∃ t, Segment (engine c p) p.ret u (((Wait.slotPlan p i .linuxRV).drop 7).take 3) t ∧
      At c p s t 13 158 ∧ t.regs.get? .x9 = some p.arg ∧ Timeout c us t ∧
      t.regs.get? .x19 = some (BitVec.ofNat 64 w.sockets.length) ∧
      t.regs.get? .x20 = some (BitVec.ofNat 64 i) ∧ Prefix c w (i+1) t := by
  have hi : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  let fd := w.sockets[i]
  obtain ⟨s1,h1⟩ := step148 e h.toAt i hi addr fd data
  let a := written c p u 148 (112+8 * i) fd
  obtain ⟨s2,h2⟩ := step152 e h1
  let b := update p a 152 2 .x7 1
  have ptr : b.regs.get? .x6 = some (vrow p i) :=
    (updateOther p a 152 2 .x7 .x6 1 (by decide) (by decide) (by decide)).trans
      ((writeOther c p u 148 (112+8 * i) fd .x6 (by decide) (by decide)).trans addr)
  obtain ⟨s3,h3⟩ := step154 e h2 i hi ptr 1 (updateHit _ _ _ _ _ _ (by decide))
  let z := written c p b 154 (116+8 * i) 1
  have keep (q : Register) (hp : q ≠ .PC) (hn : q ≠ .nextPC) (ne : q ≠ .x7) :
      z.regs.get? q = u.regs.get? q :=
    (writeOther c p b 154 (116+8 * i) 1 q hp hn).trans
      ((updateOther p a 152 2 .x7 q 1 hp ne hn).trans
        (writeOther c p u 148 (112+8 * i) fd q hp hn))
  refine ⟨z,s1.append (s2.append s3),h3,(keep .x9 (by decide) (by decide) (by decide)).trans h.arg,
    ?_,(keep .x19 (by decide) (by decide) (by decide)).trans h.count,
    (keep .x20 (by decide) (by decide) (by decide)).trans h.idx,?_⟩
  · have first := keepTime h.timed (d := 112+8 * i) (by omega) fd
    have second := keepTime first (d := 116+8 * i) (by omega) 1
    exact ⟨second.1,second.2⟩
  · intro j hj hj'
    exact prefixStep hi lt h.rows j hj hj'

end Quic.ShellTime.RISCV64.WaitProof
