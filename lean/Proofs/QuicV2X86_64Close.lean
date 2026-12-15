import Proofs.QuicV2X86_64Second

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Call os} {s t : Cpu} {x : Nat}

theorem second (e : Ready a x s) :
    ∃ t, Route a.key.base s (secondPlan a.key ++
      (if fits (count a.key) a.key.second then events (goodRows a.key) else events (badRows a.key)))
      [a.key.base+139] t ∧ Exit a t := by
  obtain ⟨p,setupPath,ready⟩ := setup e
  obtain ⟨q,copyPath,c⟩ := copyRun (clipped a.key) ready (by omega)
  have pc : q.rip = a.key.base+119 := c.pc.trans (if_neg (Nat.lt_irrefl _))
  obtain ⟨callPath,_,_,_⟩ := segment (callWalk _ q pc c.stack) (callSafe a.grants) c.work.body c.run a.code
  let u := callCpu a.key q
  obtain ⟨entry,arg,saved,bytes,width⟩ := arguments c e.more
  obtain ⟨v,d⟩ := invoke entry arg bytes width
  have path := ((setupPath.append copyPath).append callPath).append d.route
  have checked (w : Work a v.mem) :
      Route a.key.base s (secondPlan a.key) [a.key.base+139] (checkedCpu a.key v) ∧
      (checkedCpu a.key v).ms = none ∧ ambient (checkedCpu a.key v) = ambient a.s := by
    obtain ⟨steps,_,run,same⟩ :=
      segment (checkWalk a.key v d.pc d.stack) (checkSafe a.grants) w.body d.live a.code
    exact ⟨path.append steps,run,same.trans (d.stable.trans entry.stable)⟩
  have status := d.status
  have mem := d.memory
  split
  · rename_i good
    have fits' : Decode.Fits (count a.key) (Quic.Vget.width (count a.key) u.mem.read (fp a.key+40)) := by
      unfold u
      rw [width];exact good
    obtain ⟨y,ref⟩ := Decode.success fits'
    unfold u at ref
    rw [bytes,width] at ref
    have success := Decode.pair e.ref ref
    obtain ⟨positive,used⟩ := consumed a x y success
    rw [ref] at status mem
    dsimp only at status mem
    have w : Work a v.mem := mem.symm ▸ entry.work.pair _ _
    obtain ⟨steps,run,same⟩ := checked w
    obtain ⟨n,val,keep⟩ := pairReads a.key u.mem (BitVec.ofNat 64 a.key.second) (BitVec.ofNat 64 y)
    have cursorEq : nextCursor (checkedCpu a.key v) = BitVec.ofNat 64 a.key.second + cursor a.key := by
      change v.mem.readSize .q (v.regs.rsp+48) + v.mem.readSize .q (fp a.key+72) = _
      rw [d.stack,show fp a.key+8+48 = fp a.key+56 by simp [BitVec.add_assoc],mem]
      unfold u at n keep
      rw [n,keep,saved]
    have value : secondValue (checkedCpu a.key v) = BitVec.ofNat 64 y := by
      change v.mem.readSize .q (v.regs.rsp+56) = _
      rw [d.stack,show fp a.key+8+56 = fp a.key+64 by simp [BitVec.add_assoc],mem];exact val
    have atGood : (checkedCpu a.key v).rip = a.key.base+154 := by simp [checkedCpu,status]
    have rbx : (checkedCpu a.key v).regs.rbx = a.key.wire := d.rbx.trans c.rbx
    obtain ⟨t,tail,exit⟩ := goodRoute (s := checkedCpu a.key v) w atGood d.stack run same
      (d.r12.trans c.r12) (by rw [cursorEq];exact positive) success (d.r13.trans c.r13) value
      (by rw [cursorEq,rbx];exact used)
    exact ⟨t,steps.append tail,exit⟩
  · rename_i bad
    have fails : ¬ Decode.Fits (count a.key) (Quic.Vget.width (count a.key) u.mem.read (fp a.key+40)) := by
      unfold u
      rw [width];exact bad
    have ref := Decode.failure fails
    unfold u at ref
    rw [bytes] at ref
    have failure := Decode.failed_second e.ref ref
    rw [ref] at status mem
    dsimp only at status mem
    have w : Work a v.mem := mem.symm ▸ entry.work
    obtain ⟨steps,run,same⟩ := checked w
    have atBad : (checkedCpu a.key v).rip = a.key.base+169 := by
      have err : v.regs.rax = 2 := status
      simp [checkedCpu,err]
    obtain ⟨t,tail,exit⟩ := badRoute (s := checkedCpu a.key v) w failure atBad d.stack run same
    exact ⟨t,steps.append tail,exit⟩

end Quic.V2.X86_64
