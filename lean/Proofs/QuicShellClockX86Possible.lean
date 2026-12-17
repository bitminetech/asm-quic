import Proofs.QuicShellClockX86Patch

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

theorem possible (s : Cpu) (port : Port) (ans : Answer) (v : Word) (out : Mem)
    (value : Clock.returned os v ans)
    (written : Clock.Written os (destination os s port) (out.readSize .q) out.read ans)
    (frame : MemoryFrame (Clock.touched (destination os s port) ans) s.mem out) :
    ∃ t, Reply os p s port ans t := by
  exact ⟨{s with regs := {s.regs with rax := v, rsp := if os = .linux then s.regs.rsp else s.regs.rsp+8}, rip := if os = .linux then s.rip+2 else s.mem.readSize .q s.regs.rsp, mem := out, ms := none, flags := {s.flags with df := false}},
    rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩,value,written,fun x _ h => frame x h⟩

theorem failedPossible (s : Cpu) (port : Port) (code : Word) :
    ∃ t, Reply os p s port (.failure code) t :=
  possible _ _ _ code s.mem (by cases os <;> rfl) trivial (.refl _ _)

theorem deliveredPossible (s : Cpu) (port : Port) (bytes : ShellClock.Bytes)
    (valid : (destination os s port).Valid)
    (fits : bytes.length ≤ (destination os s port).size) :
    ∃ t, Reply os p s port (.delivered bytes) t := by
  obtain ⟨out,frame,data⟩ := installBytes s.mem _ bytes valid fits
  exact possible _ _ _ (if os = .linux then BitVec.ofNat 64 bytes.length else 0)
    out (by cases os <;> rfl) ⟨fits,data⟩ frame

theorem macTimePossible (s : Cpu) (value : Word) :
    ∃ t, Reply .macos p s .first (.word value) t :=
  possible _ _ _ value s.mem (.inr rfl) (by intro h;cases h) (.refl _ _)

theorem fileTimePossible (s : Cpu) (value : Word) (h : (destination .windows s .first).Valid) :
    ∃ t, Reply .windows p s .first (.word value) t := by
  let d := destination .windows s .first
  have fits : 8 ≤ d.size := by exact Nat.le_refl 8
  exact possible _ _ _ 0 (s.mem.writeSize .q d.base value) (.inl rfl)
    (fun _ => Quic.DerIntGet.X86_64.readWordWrite _ _ _)
    (MemoryFrame.word _ _ _ (fun i hi => offset_in h
      (show inside d d.base 8 from ⟨Nat.le_refl _,Nat.add_le_add_left fits _⟩) hi))

theorem timePossible (s : Cpu) (sample : Timespec) (h : (destination .linux s .kernel).Valid)
    (size : (destination .linux s .kernel).size = 16) :
    ∃ t, Reply .linux p s .kernel (.time sample) t := by
  let d := destination .linux s .kernel
  let a := d.base
  let n := BitVec.ofNat 64 sample.nanos.val
  let first := s.mem.writeSize .q a sample.seconds
  let out := first.writeSize .q (a+8) n
  have left : MemoryFrame d.Contains s.mem first := MemoryFrame.word _ _ _
    (fun i hi => offset_in h (show inside d a 8 from
      ⟨Nat.le_refl _,Nat.add_le_add_left (by change 8 ≤ (destination .linux s .kernel).size;omega) _⟩) hi)
  have right : MemoryFrame d.Contains first out := MemoryFrame.word _ _ _
    (fun i hi => offset_in h (inside_offset h (d := 8) (w := 8)
      (by rw [size];decide) (by decide)) hi)
  have writes := MemoryFrame.word (allowed := fun x => ∃ i < 8, x = a+8+BitVec.ofNat 64 i)
    first (a+8) n (fun i hi => ⟨i,hi,rfl⟩)
  have same : out.readSize .q a = first.readSize .q a := by
    apply MemoryFrame.read64 writes
    intro i hi hit
    obtain ⟨j,hj,eq⟩ := hit
    have bad := congrArg (fun x : Word => (x-a).toNat) eq
    change (a+BitVec.ofNat 64 i-a).toNat = (a+8+BitVec.ofNat 64 j-a).toNat at bad
    rw [BitVec.add_assoc a,BitVec.add_comm a,BitVec.add_sub_cancel,BitVec.add_comm a,BitVec.add_sub_cancel] at bad
    change (BitVec.ofNat 64 i).toNat = (BitVec.ofNat 64 8 + BitVec.ofNat 64 j).toNat at bad
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at bad
    omega
  exact possible _ _ _ 0 out rfl
    ⟨same.trans (Quic.DerIntGet.X86_64.readWordWrite _ _ _),Quic.DerIntGet.X86_64.readWordWrite _ _ _⟩ (left.trans right)

end Quic.ShellTime.X86_64
