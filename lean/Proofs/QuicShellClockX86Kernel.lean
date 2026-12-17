import Proofs.QuicShellClockX86Prefix

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem truncQ (x : Word) : Value.trunc .q x = x := by
  exact BitVec.and_allOnes

theorem signedTest (x : Word) (b : Bool) (f : Flags) :
    Cc.le.eval (Flags.logic .q x b f) = (x == 0 || x.msb) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.msb,Value.isZero,truncQ,
    Size.signBit,BitVec.msb_eq_getLsbD_last]

theorem beforeLimit (x : Word) (f : Flags) (small : x.toNat < 32) :
    Cc.ae.eval (Flags.sub .q x 32 f) = false := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,truncQ,small]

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

theorem syscall31 {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (h : Active .linux p s t) (pc : t.rip = plus p.entry 31) :
    (engine .linux p).pc t ≠ some p.ret ∧
    (engine .linux p).step t = some (.native (some ⟨plus p.entry 31,2,[]⟩) .kernel) := by
  obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 31 2 (by decide) (by decide)
    .syscall (by rfl) pc h.live
  obtain ⟨first,second,child,back⟩ := e.gates (.inl hit)
  refine ⟨fun eq => back (Option.some.inj eq),?_⟩
  have d : (t.rip-p.entry).toNat = 31 := by
    rw [pc,plus,BitVec.add_comm,BitVec.add_sub_cancel];rfl
  have no : ((image .clock .linuxX86).imports.any (fun b => b.thunk+p.slide == t.rip)) = false := rfl
  have w : width .clock .linuxX86 31 = 2 := by decide
  change advance .clock .linuxX86 p t = _
  simp only [advance,h.live,Option.isNone_none,first,second,child,no,Bool.false_eq_true,if_false,d,w,read]
  rw [pc];rfl

theorem syscall85 {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (h : Active .linux p s t) (pc : t.rip = plus p.entry 85) :
    (engine .linux p).pc t ≠ some p.ret ∧
    (engine .linux p).step t = some (.native (some ⟨plus p.entry 85,2,[]⟩) .kernel) := by
  obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 85 2 (by decide) (by decide)
    .syscall (by rfl) pc h.live
  obtain ⟨first,second,child,back⟩ := e.gates (.inl hit)
  refine ⟨fun eq => back (Option.some.inj eq),?_⟩
  have d : (t.rip-p.entry).toNat = 85 := by
    rw [pc,plus,BitVec.add_comm,BitVec.add_sub_cancel];rfl
  have no : ((image .clock .linuxX86).imports.any (fun b => b.thunk+p.slide == t.rip)) = false := rfl
  have w : width .clock .linuxX86 85 = 2 := by decide
  change advance .clock .linuxX86 p t = _
  simp only [advance,h.live,Option.isNone_none,first,second,child,no,Bool.false_eq_true,if_false,d,w,read]
  rw [pc];rfl

theorem syscall131 {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (h : Active .linux p s t) (pc : t.rip = plus p.entry 131) :
    (engine .linux p).pc t ≠ some p.ret ∧
    (engine .linux p).step t = some (.native (some ⟨plus p.entry 131,2,[]⟩) .kernel) := by
  obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 131 2 (by decide) (by decide)
    .syscall (by rfl) pc h.live
  obtain ⟨first,second,child,back⟩ := e.gates (.inl hit)
  refine ⟨fun eq => back (Option.some.inj eq),?_⟩
  have d : (t.rip-p.entry).toNat = 131 := by
    rw [pc,plus,BitVec.add_comm,BitVec.add_sub_cancel];rfl
  have no : ((image .clock .linuxX86).imports.any (fun b => b.thunk+p.slide == t.rip)) = false := rfl
  have w : width .clock .linuxX86 131 = 2 := by decide
  change advance .clock .linuxX86 p t = _
  simp only [advance,h.live,Option.isNone_none,first,second,child,no,Bool.false_eq_true,if_false,d,w,read]
  rw [pc];rfl

end Quic.ShellTime.X86_64
