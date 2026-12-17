import Proofs.QuicShellWaitARM64Exit

namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

theorem possible (s : State) (port : Port) (ans : Answer) (v : Word) (out : Memory)
    (value : Wait.returned os v ans)
    (written : Wait.Written (args s) (out.read64) ans)
    (frame : MemoryFrame (Wait.touched (profile os) port (args s)) s.mem out) :
    ∃ t, Reply os p s port ans t := by
  refine ⟨{s with regs := s.regs.write 0 v, status := .Running, mem := out, pc := if os = .linux then s.pc+4 else reg s 30},
    rfl,rfl,rfl,⟨?_,fun _ _ _ => rfl,rfl⟩,?_,written,
    fun x _ h => frame.outside x h,funext frame.perm,frame.readable⟩
  · intro j h _
    have n : j ≠ 0#5 := by intro he; subst j; contradiction
    simp [reg,RegFile.write,RegFile.read,n]
  · simpa only [reg,RegFile.write,RegFile.read,ite_true] using value

theorem failedPossible (s : State) (port : Port) (code : Word) :
    ∃ t, Reply os p s port (.failure code) t :=
  possible _ _ _ code s.mem (by cases os <;> rfl) trivial (.refl _ _)

theorem wordPossible (s : State) (port : Port) (v : Word) :
    ∃ t, Reply os p s port (.word v) t :=
  possible _ _ _ v s.mem (by cases os <;> rfl) trivial (.refl _ _)

theorem sleepPossible (s : State) :
    ∃ t, Reply .windows p s .second .unit t :=
  possible _ _ _ 0 s.mem trivial trivial (.refl _ _)

theorem timePossible (s : State) (sample : Timespec) (h : (array .linux s .kernel).Valid)
    (dst : array .linux s .kernel = ⟨(args s).a1,16⟩) :
    ∃ t, Reply .linux p s .kernel (.time sample) t := by
  let d := array .linux s .kernel
  have size : (array .linux s .kernel).size = 16 := by rw [dst]
  have addr : d.base = (args s).a1 := congrArg Region.base dst
  let a := d.base
  let n := BitVec.ofNat 64 sample.nanos.val
  let first := s.mem.write64 a sample.seconds
  let out := first.write64 (a+8) n
  have left : MemoryFrame d.Contains s.mem first := MemoryFrame.word _ _ _
    (fun i hi => offset_in h (show inside d a 8 from
      ⟨Nat.le_refl _,Nat.add_le_add_left (by change 8 ≤ (array .linux s .kernel).size;omega) _⟩) hi)
  have right : MemoryFrame d.Contains first out := MemoryFrame.word _ _ _
    (fun i hi => offset_in h (inside_offset h (d := 8) (w := 8)
      (by rw [size];decide) (by decide)) hi)
  have writes := MemoryFrame.word (allowed := fun x => ∃ i < 8, x = a+8+BitVec.ofNat 64 i)
    first (a+8) n (fun i hi => ⟨i,hi,rfl⟩)
  have same : out.read64 a = first.read64 a := by
    apply MemoryFrame.read64 writes
    intro i hi hit
    obtain ⟨j,hj,eq⟩ := hit
    have bad := congrArg (fun x : Word => (x-a).toNat) eq
    change (a+BitVec.ofNat 64 i-a).toNat = (a+8+BitVec.ofNat 64 j-a).toNat at bad
    rw [BitVec.add_assoc a,BitVec.add_comm a,BitVec.add_sub_cancel,BitVec.add_comm a,BitVec.add_sub_cancel] at bad
    change (BitVec.ofNat 64 i).toNat = (BitVec.ofNat 64 8 + BitVec.ofNat 64 j).toNat at bad
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at bad
    omega
  refine possible _ _ _ 0 out rfl ?_ (MemoryFrame.weaken (MemoryFrame.trans left right) (fun _ => Or.inl))
  unfold Wait.Written
  rw [← addr]
  exact
    ⟨same.trans (Quic.StreamCredit.ARM64.read64_write64 _ _ _),Quic.StreamCredit.ARM64.read64_write64 _ _ _⟩

end Quic.ShellTime.ARM64.WaitProof
