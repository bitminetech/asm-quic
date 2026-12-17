import Proofs.QuicShellClockARM64Prefix

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem signedTest (x : BitVec 64) :
    ConditionHolds .LE (AddWithCarry64 x (~~~0#64) true).2 = (x == 0 || x.msb) := by
  let a := 18446744073709551616#65
  have sum : (a + x.setWidth 65).setWidth 64 = x := by
    apply BitVec.eq_of_toNat_eq
    simp [a,BitVec.toNat_add,BitVec.toNat_setWidth]
    omega
  simp only [ConditionHolds,AddWithCarry64,ite_true,← BitVec.add_assoc]
  change (!(!( (a + x.setWidth 65).setWidth 64 == 0#64) &&
    ((a + x.setWidth 65).setWidth 64).msb == ((0#65 + x.signExtend 65).msb != ((a+x.setWidth 65).setWidth 64).msb))) = _
  rw [sum, BitVec.zero_add,BitVec.msb_signExtend]
  simp

theorem beforeLimit (x : Word) (small : x.toNat < 32) :
    ConditionHolds .CS (AddWithCarry64 x (~~~32#64) true).2 = false := by
  simp [ConditionHolds,AddWithCarry64,BitVec.msb_eq_decide,BitVec.toNat_add,
    BitVec.toNat_setWidth,BitVec.zeroExtend]
  omega

theorem noProgress (x : Word) (bad : x = 0 ∨ 2^64 - 4095 ≤ x.toNat) :
    (x == 0 || x.msb) = true := by
  rcases bad with rfl | bad
  · rfl
  simp [BitVec.msb_eq_decide]
  right;omega

theorem progress (x : Word) (good : 0 < x.toNat ∧ x.toNat ≤ 32) :
    (x == 0 || x.msb) = false := by
  have nonzero : x ≠ 0 := by intro h;rw [h] at good;contradiction
  simp [BitVec.msb_eq_decide]
  exact ⟨nonzero,by omega⟩

theorem syscall44 {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (h : Active .linux p s t) (pc : t.pc = plus p.entry 44) :
    (engine .linux p).pc t ≠ some p.ret ∧
    (engine .linux p).step t = some (.native (some ⟨plus p.entry 44,4,[]⟩) .kernel) := by
  obtain ⟨hit,fetch⟩ := fetched (t := t) e h.broad e.program (fun _ => Or.inl)
    e.geometry.code ⟨11,by decide⟩ (.system false 0) (by rfl) pc
  obtain ⟨first,second,child,back⟩ := e.gates hit
  refine ⟨fun eq => back (Option.some.inj eq),?_⟩
  change advance .clock (profile .linux) p t = _
  simp only [advance,h.live,first,second,child,Bool.false_eq_true,if_false,fetch,
    Option.bind_eq_bind,Option.bind_some]
  change some (Move.native (some ⟨t.pc,4,[]⟩) .kernel) = _
  rw [pc]

theorem syscall100 {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (h : Active .linux p s t) (pc : t.pc = plus p.entry 100) :
    (engine .linux p).pc t ≠ some p.ret ∧
    (engine .linux p).step t = some (.native (some ⟨plus p.entry 100,4,[]⟩) .kernel) := by
  obtain ⟨hit,fetch⟩ := fetched (t := t) e h.broad e.program (fun _ => Or.inl)
    e.geometry.code ⟨25,by decide⟩ (.system false 0) (by rfl) pc
  obtain ⟨first,second,child,back⟩ := e.gates hit
  refine ⟨fun eq => back (Option.some.inj eq),?_⟩
  change advance .clock (profile .linux) p t = _
  simp only [advance,h.live,first,second,child,Bool.false_eq_true,if_false,fetch,
    Option.bind_eq_bind,Option.bind_some]
  change some (Move.native (some ⟨t.pc,4,[]⟩) .kernel) = _
  rw [pc]

theorem syscall156 {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (h : Active .linux p s t) (pc : t.pc = plus p.entry 156) :
    (engine .linux p).pc t ≠ some p.ret ∧
    (engine .linux p).step t = some (.native (some ⟨plus p.entry 156,4,[]⟩) .kernel) := by
  obtain ⟨hit,fetch⟩ := fetched (t := t) e h.broad e.program (fun _ => Or.inl)
    e.geometry.code ⟨39,by decide⟩ (.system false 0) (by rfl) pc
  obtain ⟨first,second,child,back⟩ := e.gates hit
  refine ⟨fun eq => back (Option.some.inj eq),?_⟩
  change advance .clock (profile .linux) p t = _
  simp only [advance,h.live,first,second,child,Bool.false_eq_true,if_false,fetch,
    Option.bind_eq_bind,Option.bind_some]
  change some (Move.native (some ⟨t.pc,4,[]⟩) .kernel) = _
  rw [pc]

end Quic.ShellTime.ARM64
